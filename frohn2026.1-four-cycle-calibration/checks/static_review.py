#!/usr/bin/env python3
"""Check source/package consistency without running or certifying Lean."""
from pathlib import Path
import argparse
import json
import re
import tomllib
import yaml
import jsonschema

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / 'lean'
PIN = '31ce06eaadf4a200c0e1407c5f10953cf606b8f8'


def uncomment(text):
    # All block comments in these small packages are unnested.
    text = re.sub(r'/\-[\s\S]*?\-/', '', text)
    return re.sub(r'--[^\n]*', '', text)


def declarations(text, only=None):
    matches = list(re.finditer(r'^theorem\s+(\w+)\b', text, re.M))
    names = [m.group(1) for m in matches]
    assert len(names) == len(set(names)), 'duplicate theorem declaration'
    result = {}
    for i, match in enumerate(matches):
        if only is not None and match.group(1) not in only:
            continue
        stop = matches[i + 1].start() if i + 1 < len(matches) else len(text)
        block = text[match.start():stop]
        separator = re.search(r'\s:=\s*', block)
        assert separator is not None, 'missing proof delimiter: ' + match.group(1)
        end = separator.start()
        result[match.group(1)] = (block[:end], block[separator.end():])
    return result


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--sources-only', action='store_true', help='PDF rendering is pending')
    args = parser.parse_args()
    configs = list((LEAN / 'palomar').glob('*/comparator.json'))
    assert len(configs) == 1
    config_path = configs[0]
    config = json.loads(config_path.read_text())
    lib = config['challenge_module'].split('.')[0]
    target_dir = config_path.parent
    challenge = (target_dir / 'Challenge.lean').read_text()
    solution = (target_dir / 'Solution.lean').read_text()
    ch, so = declarations(challenge), declarations(solution)
    expected = [n.rsplit('.', 1)[1] for n in config['theorem_names']]
    assert list(ch) == expected == list(so)
    challenge_imports = re.findall(r'^import\s+(\S+)', challenge, re.M)
    pure_modules = {lib + '.' + p.stem for p in (LEAN / lib).glob('*Defs.lean')}
    assert challenge_imports and set(challenge_imports) <= pure_modules
    for module in pure_modules:
        pure = uncomment((LEAN / Path(*module.split('.'))).with_suffix('.lean').read_text())
        assert not re.search(r'^\s*(?:theorem|lemma|axiom)\s', pure, re.M), module
        imports = re.findall(r'^import\s+(\S+)', pure, re.M)
        assert set(imports) <= pure_modules | {'Mathlib'}, (module, imports)
    assert re.findall(r'^import\s+(\S+)', solution, re.M) == [lib + '.Main']
    assert not re.search(r'^\s*(?:theorem|lemma|axiom)\s',
                         uncomment((LEAN / lib / 'Defs.lean').read_text()), re.M)

    source = {}
    files = sorted((LEAN / lib).glob('*.lean'))
    public_names = []
    for path in files:
        public_names.extend(re.findall(r'^theorem\s+(\w+)\b', path.read_text(), re.M))
        for name, value in declarations(path.read_text(), only=expected).items():
            assert name not in source, 'duplicate library theorem: ' + name
            source[name] = value
    assert len(public_names) == len(set(public_names)) == len(expected)
    assert set(public_names) == set(expected), 'incomplete public inventory'
    normalize = lambda text: re.sub(r'\s+', ' ', text).strip()
    for name in expected:
        assert normalize(ch[name][0]) == normalize(so[name][0]) == normalize(source[name][0]), name
        assert re.match(r'by\s+exact\s+' + re.escape(lib + '.' + name) + r'\b',
                        so[name][1].lstrip()), 'wrong wrapper reference: ' + name
    forbidden = r'\b(?:sorry|admit|axiom|unsafe|native_decide|sorryAx)\b|debug\.skipKernelTC'
    for path in files + [target_dir / 'Solution.lean']:
        assert not re.search(forbidden, uncomment(path.read_text())), path
    assert len(re.findall(r'\bsorry\b', uncomment(challenge))) == len(expected)

    manifest = json.loads((LEAN / 'lake-manifest.json').read_text())
    mathlib = next(p for p in manifest['packages'] if p['name'] == 'mathlib')
    assert mathlib['rev'] == PIN
    assert (LEAN / 'lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.37.0-rc1'
    lake = tomllib.loads((LEAN / 'lakefile.toml').read_text())
    assert lake['lean_lib'][-1]['roots'] == [lib + '.Challenge', lib + '.Solution']
    assert set(config['permitted_axioms']) == {'propext', 'Classical.choice', 'Quot.sound'}
    assert config['enable_nanoda'] is True
    metadata = yaml.safe_load((target_dir / 'formalization.yaml').read_text())
    schema = json.loads((ROOT / 'checks' / 'formalization-v0.4.schema.json').read_text())
    jsonschema.validate(metadata, schema)
    assert metadata['status']['sorry_count'] == 0
    aligned = {name for row in metadata['alignment']['statements'] for name in row['lean']}
    assert aligned == set(expected), 'metadata alignment coverage'
    audit = (LEAN / 'scripts' / 'Audit.lean').read_text()
    expected_imports = {lib + '.' + path.stem for path in files} | {lib + '.Solution'}
    assert set(re.findall(r'^import all (\S+)', audit, re.M)) == expected_imports
    for name in expected:
        assert '``' + lib + '.' + name in audit
        assert '``FourCycleCalibrationChallenge.' + name in audit
    if not args.sources_only:
        assert (ROOT / 'docs' / 'paper.pdf').read_bytes().startswith(b'%PDF')
    assert (ROOT / 'LICENSE').is_file()

    # Check local Markdown links. External links and in-document anchors are excluded.
    for path in ROOT.rglob('*.md'):
        for target in re.findall(r'\]\(([^\s)]+)\)', path.read_text()):
            if '://' in target or target.startswith('#') or target.startswith('mailto:'):
                continue
            assert (path.parent / target.split('#')[0]).exists(), (path, target)
    print(json.dumps({'status': 'PASS', 'targets': len(expected),
                      'proof_and_solution_files': len(files) + 1,
                      'challenge_placeholders': len(expected),
                      'mathlib_revision': PIN, 'metadata_schema': 'v0.4',
                      'lean_compiled': False, 'kernel_verified': False, 'pdf_check_pending': args.sources_only}, indent=2))


if __name__ == '__main__':
    main()
