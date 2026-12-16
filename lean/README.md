# Every sufficiently large genus, strict systole gain 37/10000

The theorem is EveryGenus37.every_genus in
EveryGenus37/Conclusion.lean. Its proposition is pinned by the SHA-256
digest in pin.txt. IndependentAudit.lean checks an explicit formulation
with the natural threshold, integer genus and real natural logarithm.
Its geometric statement spells out the discrete, freely acting subgroup,
compact connected quotient, surface group presentation and displacement
infimum. The separate evidence archive records the completed replay.

## Reproduce the checks

Use Python 3.11 or later, Git and Lean 4.35.0 at commit
eb6cafb7290e8bd5f2937522d8d804f58f02bafc. Mathlib is pinned at
56a005855ea17e0b0958f73ec801ae140b0a1679. The other dependencies and
their Git commits are recorded in lake-manifest.json. The verifier needs
the compiled Git dependencies in a standard Lake packages directory.
For an offline run, point to an existing directory containing those
checkouts and their .lake/build/lib/lean directories. The Cli checkout
also has its revision checked. Its compiler objects are optional because
the proof does not import it.

Extract to a new, short path. Run from its root.

    python -B verify.py --packages /path/to/.lake/packages --lean /path/to/lean

If Lean is on PATH and the pinned packages are already in .lake/packages,
the command is simply

    python -B verify.py

The script checks the input hashes, version and checkout revisions. It
sets LEAN_PATH to the new output tree and the pinned Git dependencies.
It compiles the included Density, Transfer and EveryGenus37 modules in
dependency order with one compiler process and two threads. The two
weak style options on Transfer.Sew are inherited from the dependency's
original build script. Warnings are errors. No original local project
object files are included or needed. Precompiled third-party packages
and the Lean distribution are trusted inputs. Git HEAD checks do not
attest to the contents of third-party object files.

The archive includes the dependency closure of this proof and its audits.
The mathematical source files are copied byte for byte. Package metadata
places all local source namespaces under one root. The original sibling
path dependencies are removed, with the Git package pins retained.
imports.json gives direct imports. plan.json is the build order and
SHA256SUMS covers all inputs except the checksum file itself. See
Licenses/ for attribution and terms. The mathematical dependency
map is in Proof-map.md. Third-party attribution paths in the original
headers refer to the upstream projects. This distribution places the
DifferentialGeometry notice in Licenses/Vendored/DifferentialGeometry/NOTICE.
The gluing code in Transfer/Sew adapts material from Nihar Gargava's
Systolic growth in every genus (https://github.com/nihargargava/systole_bound).
The accompanying preprint explains the relation to this construction.

## Inspect a run

The new directory replay-37 contains the module logs, completed.jsonl,
the object files, and, only after successful completion, PASS.json.
The last module must include the final theorem's axiom report. Read
logs/EveryGenus37.IndependentAudit.txt in that directory for the statement
and all thirteen printed axiom inventories. The three final statements
must use precisely propext, Classical.choice and Quot.sound. Definitions
and supporting lemmas may use a subset. ProofAudit.lean independently
walks the transitive kernel dependencies, checks the same three axioms
and rejects reliance on Density.density or Transfer.transfer.

To stop at a module boundary, create an empty file replay-37/PAUSE.
After removing that file, explicitly add --resume to the same command.
The verifier checks the prior source manifest and all previously completed
log and object hashes before resuming. A resumed run records its prior
module count. An interrupted or partial run has no passing status.

## Comparing the source with the recorded run

The 16 December 2026 verification compiled all 1,409 local modules from
scratch using pinned, precompiled third-party dependencies. The archive
EveryGenus37-0fff719ce0bb-evidence.zip contains the original input manifest,
compiler logs, completion ledger and replay-37/PASS.json. Keep it zipped.
From this extracted source directory run

    python -B check_evidence.py /path/to/EveryGenus37-0fff719ce0bb-evidence.zip

This offline check uses only Python's standard library. It checks the
recorded hashes and module ledger without calling Lean. Use verify.py
above to type-check the proofs yourself. The evidence file receipts.py
documents the original build environment and needs the original build
tree. It is not the entry point for either check.

The original manifest starts with 0fff719ce0bb. This distribution revises
the README, replaces Development.md with the mathematical proof map,
adds the upstream notice and this comparison script, and regenerates
SHA256SUMS. These changes give a new archive and manifest hash. Every
Lean file, verify.py, and all dependency pins and build inputs are
byte-identical to the recorded run. The evidence retains its original
manifest. Compare statement, axioms and module hashes across runs.
Timestamps and the descriptive metadata hashes will differ.
