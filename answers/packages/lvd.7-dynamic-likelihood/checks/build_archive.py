"""Write the standalone, deterministic Palomar source archive and checksum."""
import hashlib
from pathlib import Path
import zipfile


if __name__ == "__main__":
    root = Path(__file__).resolve().parents[1]
    output = root / "palomar-source.zip"
    material = ("checks", "code", "docs", "examples", "lean")
    top_level = ("LICENSE", "README.md", "RESEARCH_NOTE.md", "VERIFICATION.md")
    paths = [root / name for name in top_level]
    ignored = {".lake", "__pycache__"}
    for directory in material:
        paths.extend(path for path in (root / directory).rglob("*")
                     if path.is_file() and not ignored.intersection(path.relative_to(root).parts))
    with zipfile.ZipFile(output, mode="w") as archive:
        for path in sorted(paths):
            stamp = zipfile.ZipInfo(path.relative_to(root).as_posix(), (2026, 12, 4, 0, 0, 0))
            stamp.create_system = 3
            stamp.external_attr = 0o100644 << 16
            archive.writestr(stamp, path.read_bytes(), compress_type=zipfile.ZIP_DEFLATED,
                             compresslevel=9)
    checksum = hashlib.sha256(output.read_bytes()).hexdigest()
    (root / "palomar-source.sha256").write_text(f"{checksum}  {output.name}\n")
