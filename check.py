"""Check the distributed artifacts and recorded run offline with Python 3.11+."""
from pathlib import Path
from hashlib import sha256
import subprocess
import sys

root = Path(__file__).resolve().parent
for line in (root / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
    digest, name = line.split("  ", 1)
    if sha256((root / name).read_bytes()).hexdigest() != digest:
        sys.exit(f"Checksum mismatch: {name}")
print("PASS: paper, Lean manifest and verification artifacts", flush=True)
subprocess.run([sys.executable, "-B", str(root / "lean/check_evidence.py"),
                str(root / "verification/EveryGenus37-0fff719ce0bb-evidence.zip")],
               check=True)
