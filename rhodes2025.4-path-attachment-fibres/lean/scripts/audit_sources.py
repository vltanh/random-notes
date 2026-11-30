#!/usr/bin/env python3
"""Static source/statement audit only; not Lean elaboration or kernel checking."""
from pathlib import Path
import json
import re
import subprocess
import sys
ROOT=Path(__file__).resolve().parents[1]

def strip_comments(s):
    out=[];i=0;depth=0
    while i<len(s):
        if s.startswith('/-',i):depth+=1;i+=2
        elif depth and s.startswith('-/',i):depth-=1;i+=2
        elif depth:i+=1
        elif s.startswith('--',i):
            j=s.find('\n',i);i=len(s) if j<0 else j
        else:out.append(s[i]);i+=1
    return ''.join(out)

def main():
    subprocess.run([sys.executable,str(ROOT/'scripts/sync_palomar.py'),'--check'],check=True)
    files=list((ROOT/'PathAttachment').glob('*.lean'))+[ROOT/'palomar/PathAttachment/Solution.lean']
    count=0
    for p in files:
        txt=strip_comments(p.read_text())
        bad=re.findall(r'\b(sorry|admit|axiom|unsafe|native_decide)\b',txt)
        if bad:raise SystemExit((str(p),bad))
        count+=len(re.findall(r'^\s*(?:theorem|lemma)\s+',txt,re.M))
    challenge=strip_comments((ROOT/'palomar/PathAttachment/Challenge.lean').read_text())
    targets=json.loads((ROOT/'scripts/targets.json').read_text())
    assert len(re.findall(r'\bsorry\b',challenge))==len(targets)
    assert 'import PathAttachment.' not in challenge
    print(json.dumps({'implementation_and_solution_files':len(files),'proof_declarations':count,
       'independent_targets':len(targets),'challenge_holes':len(targets),
       'implementation_admissions':0,'custom_axioms':0,
       'lean_compiled':False,'status':'source audit passed'},indent=2))

if __name__=='__main__':main()
