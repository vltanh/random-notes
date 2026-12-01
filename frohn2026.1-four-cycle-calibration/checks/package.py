#!/usr/bin/env python3
"""Create a deterministic source/PDF archive; no verification claim is implied."""
from pathlib import Path
import hashlib,json,zipfile
root=Path(__file__).resolve().parents[1]
exclude={'submission.zip','submission.sha256','manifest.json'}
paths=[]
for p in sorted(root.rglob('*')):
    if not p.is_file() or p.name in exclude:continue
    rel=p.relative_to(root)
    if any(part in {'.lake','__pycache__'} for part in rel.parts):continue
    if p.suffix in {'.aux','.log','.out','.toc','.pyc'}:continue
    paths.append(p)
manifest={str(p.relative_to(root)):hashlib.sha256(p.read_bytes()).hexdigest() for p in paths}
(root/'manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
paths.append(root/'manifest.json')
with zipfile.ZipFile(root/'submission.zip','w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
    for p in paths:
        zi=zipfile.ZipInfo(str(p.relative_to(root)),(2026,11,29,0,0,0))
        zi.compress_type=zipfile.ZIP_DEFLATED
        zi.external_attr=0o100644<<16
        z.writestr(zi,p.read_bytes())
hash_=hashlib.sha256((root/'submission.zip').read_bytes()).hexdigest()
(root/'submission.sha256').write_text(hash_+'  submission.zip\n')
print(json.dumps({'archive':'submission.zip','files':len(paths),'sha256':hash_}))
