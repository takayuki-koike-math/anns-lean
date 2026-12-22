# Verifying ANNS Lean

[Scope](../README.md#coverage) · [Assumptions](ASSUMPTIONS.md) · [Search](search.html) · [日本語](../README.ja.md#検証と著者について)

## Reproduce the checks

Use the `v0.81.0` tag (Lake package `0.81.0`) and record the commit ID. The `main` branch can move.

Install Git, Elan and Python 3.11 or newer. From the repository root, run the following commands.

```sh
git rev-parse HEAD
lake env lean --version
python3 scripts/build_index.py --check
python3 scripts/search_index.py --check
lake exe cache get
python3 scripts/verify.py
```

The [toolchain](../lean-toolchain) and [dependency revisions](../lake-manifest.json) specify the Lean environment. The index commands compare generated material with the files in the checkout. The cache command retrieves compiled dependencies. The verification script checks metadata, builds the library, type-checks the examples and runs the axiom audit. For a quick metadata check alone, run `python3 scripts/verify.py --metadata-only`. That command does not build Lean or verify proofs.

## Interpret the results

- Inspect the type with `#check` and the axioms with `#print axioms`. A theorem's explicit parameters appear in its type. The axiom list alone cannot identify assumptions supplied by a caller.
- The proof audit checks dependencies against Lean's standard axioms `propext`, `Classical.choice` and `Quot.sound`. The [assumptions guide](ASSUMPTIONS.md) addresses external mathematical inputs separately.
- Check the original hypotheses and conclusion in the notes before reusing a result. Lean verifies the formal statement. Its correspondence with the text calls for mathematical review.

## What the catalog covers

The library lists 698 ANNS entries with Lean declarations, including 581 marked Lean-checked, 26 partial entries and 91 definitions or notation. The first count includes the mathematical statements of III.1.37. The finder also lists the [Riemann surface supplement](RIEMANN.md), [23 Oka entries](OKA_INDEX.md) and 179 references to the notes alone.

[Chapter III §2](CHAPTER_III.md) has 168 Lean-checked results, 39 definitions or notation and two references to the notes. Its included main results require no external theorem from the [registry](external-inputs.json). [III.2.72](RESOLUTION.md) uses an ordered, locally finite resolution. A counterexample rules out a single sequence indexed by the natural numbers in full generality.

[Chapter III §3](CHAPTER_III.md#local-dynamics) has 18 Lean-checked results, three definitions, five partial entries and four references to the notes alone. [III.3.12](CHAPTER_III.md#brjuno-yoccoz) gives the Brjuno–Yoccoz criterion for irrational rotation numbers. [III.3.23](CHAPTER_III.md#exterior-convergence) covers subsequential convergence of exterior maps and locally uniform convergence of their inverses at finite points.

Items labelled *Question* or *Problem* are references to the notes only. They are excluded from the Lean counts. The project claims no research priority on them and does not seek to restrict independent research or publication.

## Release check for v0.81.0

Starting from [the revised main branch](https://github.com/takayuki-koike-math/anns-lean/commit/d8cacb35c3b4b3baa07f65975d23bbd40ec992d6), we reused compiled objects for unchanged dependencies. This was an incremental check. We recompiled all 467 new proof modules against the integrated imports and replayed them in the Lean kernel. We also compiled `ANNS.ChapterIII` and `ANNS`, checked 367 examples in 40 new files and checked the generated declaration lists.

[`Release81BatchAudit`](../Verification/Release81BatchAudit.lean) followed dependencies of 3,058 declarations through 157,339 reachable constants. It found only the three allowed axioms and no dependence on the three excluded inputs. The audit includes generated declarations. The search index exposes 1,947 new declarations for use in other projects. See the [machine-readable report](../Verification/v0.81.0.json).

The 467 module files contain 3,060 constants. Lean assigns two generated `congr_simp` theorems to existing modules in the integrated environment. This accounts for the 3,058 starting declarations above. The separate kernel replay checks 3,056 logical constants and identifies four compiler-generated implementations of recursive definitions.

[ClosureAudit](../Verification/ClosureAudit.lean) also traces dependencies through proof terms and inductive constructors. Its results differ from Lean’s standard axiom collector in 14 cases. The one new case is `ANNS.ChapterIII.ComplexGeometry.CurveReference.branch._proof_1`. The standard collector reports no axioms for this Hausdorff condition. Following the constructor `T2Space.mk` also reaches the three allowed axioms through `Set.instCompleteAtomicBooleanAlgebra`. The verification script checks the exact names and both lists in every case.

[III.3.11](CHAPTER_III.md#herman-global) covers global sufficiency. The local converse still assumes `QuadraticCompacta`. The [disk calculation in III.2.177](CHAPTER_III.md#curve-metrics) assumes a specified covering and a disk identification.
