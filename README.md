# Hyperbolic systoles beyond 4/3 in every sufficiently large genus

**Elias Badalov** · Independent Researcher · December 16, 2026

[Read the paper](paper/every-genus-systoles.pdf) · [Theorem in Lean](lean/EveryGenus37/Statement.lean) · [Proof map](lean/Proof-map.md) · [Verification](#verification)

For every sufficiently large integer $g$, there exists a closed, connected, orientable hyperbolic surface $X$ of curvature $-1$ and genus exactly $g$ such that

$$
\operatorname{sys}(X) > \left(\frac{4}{3}+\frac{37}{10000}\right)\log g.
$$

Here the systole is the length of the shortest noncontractible closed geodesic and the logarithm is natural. The construction gives a fixed improvement in the leading coefficient for every sufficiently large genus. The optimal coefficient remains open.

## Reading the proof

1. [The geometric definitions](lean/Density/Statement.lean) specify the marked quotient of the hyperbolic plane and define the systole by displacement. [IndependentAudit.lean](lean/EveryGenus37/IndependentAudit.lean) spells out the integer quantifiers and quotient hypotheses.
2. [FullArithmetic.lean](lean/EveryGenus37/FullArithmetic.lean) assembles the arithmetic estimates. The [proof map](lean/Proof-map.md) identifies the individual lemmas and their dependencies.
3. [GeometricSewing.lean](lean/EveryGenus37/GeometricSewing.lean) supplies the gluing result used to reach the prescribed genus. [Conclusion.lean](lean/EveryGenus37/Conclusion.lean) proves `EveryGenus37.every_genus` with the [exact target](lean/EveryGenus37/Statement.lean).

## Verification

**Check the published evidence offline.** From the repository root with Python 3.11 or later, run

```sh
python -B check.py
```

This checks the paper, source files, audit reports and recorded compiler logs. Expect a PASS for 1,409 modules. This command does not run Lean.

**Check the proof with Lean.** Use a fresh checkout, Git, Python 3.11+, Lean 4.35.0 and the compiled packages pinned in [lake-manifest.json](lean/lake-manifest.json). With the pinned toolchain installed, the usual online setup from the repository root is

```sh
cd lean
lake exe cache get
python -B verify.py
```

If you already have the compiled dependencies, skip the cache step and use the [offline instructions](lean/README.md). Use a short checkout path on Windows. The verifier checks versions and source hashes before compiling the local modules. Successful completion writes `lean/replay-37/PASS.json`. Compare the statement, module count and axioms with the recorded run. Timestamps and documentation hashes can differ.

### Recorded run

The [December 16 verification](verification/EveryGenus37-PASS.json) compiled 1,409 local modules from zero using pinned, precompiled third-party dependencies. The final theorem uses only `propext`, `Classical.choice` and `Quot.sound`. The [statement audit](verification/EveryGenus37.IndependentAudit.txt), [expanded statement](verification/EveryGenus37.ExpandedAudit.txt) and [dependency audit](verification/EveryGenus37.ProofAudit.txt) are included. These checks concern the formal statement. The exposition and its correspondence with the geometric model remain open to independent review.

## Citation and reuse

- [Preprint on Figshare](https://doi.org/10.6084/m9.figshare.35341615) · [Editable LaTeX archive](paper/every-genus-systoles-source.zip) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
- [Lean formalization on Figshare](https://doi.org/10.6084/m9.figshare.35347135) · [Apache 2.0](LICENSE), subject to the [third-party licenses and notices](lean/Licenses/). The `lean/` directory contains the extracted distribution. See the [source notes](lean/README.md) for attribution, including the gluing code adapted from [Systolic growth in every genus](https://github.com/nihargargava/systole_bound).

The proofs in this paper were developed and checked with assistance from AI tools provided by OpenAI and Anthropic.
