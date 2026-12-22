# Verifying ANNS Lean

[Scope](../README.md#coverage) · [Assumptions](ASSUMPTIONS.md) · [Search](search.html) · [日本語](../README.ja.md#検証と著者について)

## Reproduce the checks

Use the `v0.84.0` tag (Lake package `0.84.0`) and record the commit ID. The `main` branch can move.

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

The library lists 700 ANNS entries with Lean declarations, including 586 marked Lean-checked, 23 partial entries and 91 definitions or notation. The first count includes the mathematical statements of III.1.37. The finder also lists the [Riemann surface supplement](RIEMANN.md), [23 Oka entries](OKA_INDEX.md) and 177 references to the notes alone.

[Chapter III §2](CHAPTER_III.md) has 168 Lean-checked results, 39 definitions or notation and two references to the notes. Its included main results require no external theorem from the [registry](external-inputs.json). [III.2.72](RESOLUTION.md) uses an ordered, locally finite resolution. A counterexample rules out a single sequence indexed by the natural numbers in full generality.

[Chapter III §3](CHAPTER_III.md#local-dynamics) has 23 Lean-checked results, three definitions, two partial entries and two references to the notes alone. [III.3.12](CHAPTER_III.md#brjuno-yoccoz) gives the Brjuno–Yoccoz criterion for irrational rotation numbers. The partial entries are III.3.6 (smooth case outstanding) and III.3.30 (rotation comparison for a prescribed compactum outstanding).

Items labelled *Question*, *Problem* or *Conjecture* are references to the notes only. They are excluded from the Lean counts. The project claims no research priority on them and does not seek to restrict independent research or publication.

## Release check for v0.84.0

This incremental check starts from [v0.83.0](https://github.com/takayuki-koike-math/anns-lean/commit/9bc6cdc51ab9c6157e6dc4201e4b8c6f3ef028b9). We recompiled 57 new proof modules, replayed them in the Lean kernel, built both `ANNS.ChapterIII` and `ANNS`, and checked 4 examples in 2 files and the generated catalogs. The index adds 195 declarations. See the [verification report](../Verification/v0.84.0.json).

[Release84BatchAudit](../Verification/Release84BatchAudit.lean) traced 337 declarations through 77,011 reachable constants. It found only the three permitted axioms and no dependence on the three excluded inputs. Kernel replay checked 337 logical constants.

[ClosureAudit](../Verification/ClosureAudit.lean) also follows inductive constructors. Its 14 differences from Lean’s standard axiom collector are the same as in [v0.83.0](../Verification/v0.83.0.json). Both methods find only the allowed axioms. The verification script checks the names and both lists in each case.

[III.3.23(ii)](CHAPTER_III.md#exterior-convergence) proves convergence of the conjugated maps on a common annulus across the unit circle and convergence of their rotation numbers modulo one. The proof of [III.3.24](CHAPTER_III.md#siegel-compacta) uses this convergence to compare rotations in (265).

The [III.3.18 examples](../Examples/PerezContact.lean) apply Pérez-Marco’s existence theorem without supplying the quadratic irrational case as a hypothesis. The Lean theorem constructs a compactum for any rotation angle. The distinction between this construction and a compactum given in advance matters for III.3.30.
