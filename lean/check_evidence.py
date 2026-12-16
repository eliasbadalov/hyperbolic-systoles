"""Compare the distributed source and the recorded Lean run. Python 3.11+."""
import hashlib
import json
import sys
import zipfile
from pathlib import Path

root = Path(__file__).resolve().parent

def require(test, message):
    if not test:
        raise SystemExit(message)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def entries(data):
    return {name: digest for digest, name in
            (line.split("  ", 1) for line in data.decode().splitlines())}

if len(sys.argv) != 2:
    raise SystemExit("Usage: python -B check_evidence.py EVIDENCE.zip")
evidence = Path(sys.argv[1])
require(sha(evidence.read_bytes()) == "c584dcfeed2cbaea4ad6815ddae3a9bdf8dc98b39772c5e00330bd98ababb9d1",
        "Incorrect evidence archive")
src = entries((root / "SHA256SUMS").read_bytes())
for name, digest in src.items():
    require(sha((root / name).read_bytes()) == digest, "Incorrect source file " + name)
with zipfile.ZipFile(evidence) as archive:
    get = archive.read
    for name, digest in entries(get("SHA256-RECEIPTS")).items():
        require(sha(get(name)) == digest, "Incorrect evidence file " + name)
    report = json.loads(get("replay-37/PASS.json"))
    require(sha(get("SHA256SUMS")) == report["manifest"], "Incorrect manifest")
    original = entries(get("SHA256SUMS"))
    require({n for n in original if original[n] != src.get(n)} ==
            {"Development.md", "README.md"}, "Unexpected change to original inputs")
    require(set(src) - set(original) ==
            {"Proof-map.md", "Licenses/Vendored/DifferentialGeometry/NOTICE",
             "check_evidence.py"}, "Unexpected additional files")
    ledger = get("replay-37/completed.jsonl")
    require(sha(ledger) == report["ledger"], "Incorrect ledger")
    rows = [json.loads(s) for s in ledger.splitlines()]
    require(len(rows) == report["modules"] == 1409 and
            report["started_with_completed_modules"] == 0, "Unexpected module count")
    require([r["module"] for r in rows] == json.loads(get("plan.json")), "Incorrect order")
    for row in rows:
        m = row["module"]
        require(src[m.replace(".", "/") + ".lean"] == row["source"], "Source " + m)
        require(sha(get("replay-37/logs/" + m + ".txt")) == row["log"], "Log " + m)
    for theorem in ["EveryGenus37.every_genus", "EveryGenus37.Audit.integer_every_genus",
                    "EveryGenus37.Audit.marked_quotient_every_genus"]:
        require(dict(report["axioms"])[theorem] == "propext, Classical.choice, Quot.sound",
                "Unexpected axiom inventory for " + theorem)
print("PASS: verified 1409 module source and log hashes against the recorded run.")
print("This checks the evidence only. Run verify.py for a fresh Lean proof check.")
