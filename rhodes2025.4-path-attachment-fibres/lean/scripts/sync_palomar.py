#!/usr/bin/env python3
"""Generate independent Challenge definitions and exact theorem interfaces.

The Challenge imports Mathlib only. Its model declarations retain the library's
fully qualified names, so Comparator can compare two independently loaded
environments. Solution imports the proof library and proves the same targets.
"""
import argparse
import json
from pathlib import Path
import re

ROOT=Path(__file__).resolve().parents[1]
MODULES=['Defs','Fibres','Covers','Runs','Decoder','Feasibility','Splitting','Dense',
         'NetworkCount','Physical','Routing','LadderRouting','AtomLadder','NetworkLink','Spectrum','Main']
TARGETS=[
 'atom_physical_distance','physicalAtom_spec','same_profile_iff','recover_decode',
 'reconstruct_profile','raw_profile_realization','raw_profile_necessity',
 'run_minimum_sites','singleton_run_obstruction','cover_sites_injective',
 'refined_mass','refined_card','refined_sites_injective','refined_same_profile',
 'uniform_minimum_sites','arbitrarily_large_site_minimum',
 'binary_degree_count','one_sink_reticulation_count','ladder_binary_degrees',
 'dag_attachment_law','graph_reticulation_lower_for_route',
 'network_profile_necessary_conditions','network_reticulation_minimum_lower',
 'dag_route_mean_pos','dag_route_source_bound','weighted_ladder_realization',
 'weighted_ladder_constant_length','atom_ladder_realizes','refined_optimal_law',
 'network_feasibility_iff','network_witness_minimum_lower','network_reticulation_spectrum',
]
DECL=re.compile(r'^(?:(?:noncomputable|private|protected)\s+)?(def|abbrev|structure|inductive|instance|theorem|lemma)\s+([^\s({:\[]+)',re.M)


def declarations(text):
    matches=list(DECL.finditer(text))
    for k,m in enumerate(matches):
        block=text[m.start():matches[k+1].start() if k+1<len(matches) else len(text)]
        block=re.sub(r'^end(?: PathAttachment)?\s*$','',block,flags=re.M).strip()
        # Remove trailing comments describing the next declaration; comments
        # inside the declaration are retained without affecting its interface.
        yield m.group(1),m.group(2),block


def arguments(header):
    tail=header[len('theorem '):]
    tail=tail[tail.index(' '):].lstrip()
    args=[];i=0
    while i<len(tail):
        if tail[i].isspace():i+=1;continue
        if tail[i]==':':break
        if tail[i] not in '([{':raise ValueError(('binder',tail[i:i+60]))
        left=tail[i];right={'(':')','{':'}','[':']'}[left]
        level=1;j=i+1
        while level:
            if tail[j]==left:level+=1
            elif tail[j]==right:level-=1
            j+=1
        group=tail[i+1:j-1]
        if left=='[':args.append('_')
        else:
            names=group.split(':',1)[0].strip().split()
            args.extend(names)
        i=j
    return ' '.join(args)


def products():
    definitions=[];theorems={};locations={}
    for module in MODULES:
        path=ROOT/'PathAttachment'/f'{module}.lean'
        if not path.exists():continue
        for kind,name,block in declarations(path.read_text()):
            if kind in {'theorem','lemma'}:
                header=block.split(':= by',1)[0].rstrip()
                if kind=='lemma':header='theorem'+header[len('lemma'):]
                theorems[name]=header;locations[name]=module
            else:definitions.append(block)
    extra_path=ROOT/'scripts'/'additional_targets.json'
    targets=TARGETS+(json.loads(extra_path.read_text()) if extra_path.exists() else [])
    missing=[x for x in targets if x not in theorems]
    if missing:raise ValueError(('missing targets',missing))
    intro='module\n\npublic import Mathlib\n\n@[expose] public section\n\nnoncomputable section\n\n'
    challenge=intro+'namespace PathAttachment\n\n'+'\n\n'.join(definitions)+'\n\nend PathAttachment\n\n'
    challenge+='namespace PathAttachmentChallenge\n\nopen PathAttachment\n\n'
    solution='module\n\npublic import PathAttachment.Main\n\n@[expose] public section\n\nnoncomputable section\n\nnamespace PathAttachmentChallenge\n\nopen PathAttachment\n\n'
    for name in targets:
        header=theorems[name]
        challenge+=header+' := by\n  sorry\n\n'
        solution+=header+' := by\n  exact @PathAttachment.'+name+' '+arguments(header)+'\n\n'
    challenge+='end PathAttachmentChallenge\n'
    solution+='end PathAttachmentChallenge\n'
    config={'challenge_module':'PathAttachment.Challenge','solution_module':'PathAttachment.Solution',
       'theorem_names':['PathAttachmentChallenge.'+x for x in targets],
       'definition_names':[], 'permitted_axioms':['propext','Quot.sound','Classical.choice'],
       'enable_nanoda':True}
    audit='import PathAttachment.Main\n\n'+'\n'.join('#print axioms PathAttachment.'+x for x in targets)+'\n'
    return {'palomar/PathAttachment/Challenge.lean':challenge,
            'palomar/PathAttachment/Solution.lean':solution,
            'palomar/PathAttachment/comparator.json':json.dumps(config,indent=2)+'\n',
            'scripts/Audit.lean':audit,
            'scripts/targets.json':json.dumps([{'name':x,'module':locations[x]} for x in targets],indent=2)+'\n'}


def main():
    ap=argparse.ArgumentParser();ap.add_argument('--check',action='store_true');args=ap.parse_args()
    out=products()
    for relative,text in out.items():
        p=ROOT/relative
        if args.check:
            if not p.exists() or p.read_text()!=text:raise SystemExit(f'out of sync: {relative}')
        else:p.parent.mkdir(parents=True,exist_ok=True);p.write_text(text)
    print(json.dumps({'mode':'check' if args.check else 'generate','products':len(out),
        'targets':len(json.loads(out['scripts/targets.json'])),'status':'passed'}))


if __name__=='__main__':main()
