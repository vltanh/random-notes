#!/usr/bin/env python3
"""Build a deterministic source/PDF submission bundle; does not run Lean."""
from pathlib import Path
import gzip
import hashlib
import json
import re
import tarfile
import zipfile

ROOT = Path(__file__).resolve().parents[1]
standalone = ROOT / 'RepresentativeLadder-source.tar.gz'
source_files = {
    path.relative_to(ROOT / 'lean'): path
    for path in (ROOT / 'lean').rglob('*')
    if path.is_file() and not {'.lake', '__pycache__'} & set(path.relative_to(ROOT).parts)
}
for name in ('paper.tex', 'paper.pdf'):
    relative = Path('docs') / name
    source_files[relative] = ROOT / relative
with standalone.open('wb') as raw, gzip.GzipFile(filename='', fileobj=raw, mode='wb',
                                               mtime=0) as compressed:
    with tarfile.open(fileobj=compressed, mode='w') as archive:
        for relative, path in sorted(source_files.items()):
            info = archive.gettarinfo(str(path), str(Path('RepresentativeLadder') / relative))
            info.mtime = 0
            info.uid = info.gid = 0
            info.uname = info.gname = ''
            info.mode = 0o644
            with path.open('rb') as file:
                archive.addfile(info, file)
with tarfile.open(standalone) as archive:
    for entry in archive.getmembers():
        relative = Path(entry.name).relative_to('RepresentativeLadder')
        assert archive.extractfile(entry).read() == source_files[relative].read_bytes()

GENERATED = {'submission.zip', 'submission.zip.sha256', 'MANIFEST.json'}
SKIP_PARTS = {'.git', '.lake', '__pycache__', 'rendered', 'tmp'}
SKIP_SUFFIXES = {'.pyc', '.aux', '.log', '.out', '.fls', '.fdb_latexmk', '.synctex.gz'}

def payload_files():
    return sorted(p for p in ROOT.rglob('*') if p.is_file()
                  and p.name not in GENERATED
                  and not any(x in SKIP_PARTS for x in p.relative_to(ROOT).parts)
                  and p.suffix not in SKIP_SUFFIXES)

files = payload_files()
required = ['README.md', 'docs/RESEARCH.md', 'SUBMISSION.md', 'docs/paper.tex',
            'docs/paper.pdf', 'checks/verify.py', 'lean/lakefile.toml', 'lean/lake-manifest.json',
            'lean/lean-toolchain']
for path in required:
    if not (ROOT/path).is_file():
        raise SystemExit(f'Missing required deliverable: {path}')
palomar = ROOT / 'lean/palomar/RepresentativeLadder'
config = json.loads((palomar / 'comparator.json').read_text())
interfaces = []
for module in ('Challenge', 'Solution'):
    source = (palomar / (module + '.lean')).read_text()
    signatures = re.findall(r'(?ms)^theorem (\w+)(.*?) := by', source)
    interfaces.append(signatures)
assert interfaces[0] == interfaces[1], 'Challenge and Solution signatures differ'
assert ['RepresentativeLadderChallenge.' + name for name, _ in interfaces[0]] == config['theorem_names']

manifest = {'format':1, 'verification':'Lean uncompiled draft with four unfinished proofs',
            'files':[{'path':p.relative_to(ROOT).as_posix(), 'bytes':p.stat().st_size,
                      'sha256':hashlib.sha256(p.read_bytes()).hexdigest()}
                     for p in files]}
manifest_path = ROOT/'MANIFEST.json'
manifest_path.write_text(json.dumps(manifest, indent=2, ensure_ascii=False)+'\n')
files.append(manifest_path)
with zipfile.ZipFile(ROOT/'submission.zip', 'w', zipfile.ZIP_DEFLATED,
                     compresslevel=9) as archive:
    for path in sorted(files):
        info = zipfile.ZipInfo(path.relative_to(ROOT).as_posix(), (2026,12,4,0,0,0))
        info.compress_type = zipfile.ZIP_DEFLATED
        info.external_attr = 0o100644 << 16
        archive.writestr(info, path.read_bytes(), compress_type=zipfile.ZIP_DEFLATED,
                         compresslevel=9)
digest = hashlib.sha256((ROOT/'submission.zip').read_bytes()).hexdigest()
(ROOT/'submission.zip.sha256').write_text(digest+'  submission.zip\n')
with zipfile.ZipFile(ROOT/'submission.zip') as archive:
    assert archive.testzip() is None
    for f in manifest['files']:
        assert hashlib.sha256(archive.read(f['path'])).hexdigest() == f['sha256']
print(f'PASS: {len(files)} archive entries, all payload hashes verified; SHA-256 {digest}')
