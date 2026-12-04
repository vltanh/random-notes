"""Create and byte-check a deterministic standalone Palomar source archive."""

from gzip import GzipFile
from hashlib import sha256
from pathlib import Path
from tarfile import TarInfo, open as tar_open
from io import BytesIO

root = Path(__file__).resolve().parents[1]
archive = root / "submission" / "palomar-submission.tar.gz"
files = [root / "README.md", root / "selective_quartets.py"]
for name in ("lean", "docs", "checks", "examples"):
    files.extend(path for path in (root / name).rglob("*")
                 if path.is_file() and not ({".lake", "__pycache__"} & set(path.parts)))
content = {str(path.relative_to(root)): path.read_bytes() for path in files}
license_path = root / "LICENSE"
if not license_path.is_file():
    license_path = root.parents[2] / "LICENSE"
content["LICENSE"] = license_path.read_bytes()
archive.parent.mkdir(parents=True, exist_ok=True)
with archive.open("wb") as stream, GzipFile(fileobj=stream, mode="wb", filename="", mtime=0) as compressed:
    with tar_open(fileobj=compressed, mode="w") as bundle:
        for name, data in sorted(content.items()):
            member = TarInfo(f"{root.name}/{name}")
            member.mode = 0o644
            member.size = len(data)
            bundle.addfile(member, BytesIO(data))
with tar_open(archive) as bundle:
    assert set(bundle.getnames()) == {f"{root.name}/{name}" for name in content}
    for name, data in content.items():
        assert bundle.extractfile(f"{root.name}/{name}").read() == data
digest = sha256(archive.read_bytes()).hexdigest()
(archive.parent / "SHA256SUMS").write_text(f"{digest}  {archive.name}\n")
print(f"Checked {len(content)} archive members byte for byte")
