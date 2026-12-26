# Verifying ANNS Lean

[Scope](../README.md#coverage) · [Assumptions](ASSUMPTIONS.md) · [Search](search.html) · [日本語](../README.ja.md#検証と著者について)

## Reproduce the checks

Use the `v0.89.0` tag (Lake package `0.89.0`) and record the commit ID. The `main` branch can move.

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

The library lists 742 ANNS entries with Lean declarations, including 616 marked Lean-checked, 24 partial entries and 102 definitions or notation. The first count includes the mathematical statements of III.1.37. The finder also lists the [Riemann surface supplement](RIEMANN.md), [23 Oka entries](OKA_INDEX.md) and 135 references to the notes alone.

[Chapter III §2](CHAPTER_III.md) has 168 Lean-checked results, 39 definitions or notation and two references to the notes. Its included main results require no external theorem from the [registry](external-inputs.json). [III.2.72](RESOLUTION.md) uses an ordered, locally finite resolution. A counterexample rules out a single sequence indexed by the natural numbers in full generality.

[Chapter III §3](CHAPTER_III.md#local-dynamics) has 25 Lean-checked results, three definitions, one partial entry and one reference to the notes alone.

All 12 items labelled *Question*, *Problem* or *Conjecture* are references to the notes only. They are excluded from the Lean counts. The project claims no research priority on them and does not seek to restrict independent research or publication.

## Release check for v0.89.0

The [verification record](../Verification/v0.89.0.json) covers the changes since [this commit](https://github.com/takayuki-koike-math/anns-lean/commit/5ef7a28b8838d8b4b10a1cabe9e6543fa381f90f). We reused checked dependencies from v0.88.0 whose sources match this release. The checks below cover the additions. They do not include a clean rebuild or a kernel replay of the entire library.

- Lean compiled 210 new modules, checked 240 examples and loaded the results together through both `ANNS.Ueda` and `ANNS`. The kernel rechecked 2,165 constants in the new modules.
- We checked the types and axiom dependencies of 1,155 named declarations. The [dependency audit](../Verification/Release89BatchAudit.lean) traversed 134,902 declarations from 2165 roots. It found no dependency on any of the three external theorem inputs in the registry.
- The [formal spaces guide](FORMAL_SPACES.md) and the [affine bundle guide](JETS_AND_AFFINE.md) include examples in English and Japanese. We type-checked 364 declarations in 24 shared guide blocks and 13 command-line examples.
- We checked 352 queries against their intended declarations. All 12 source-only Questions, Problems and Conjectures remain outside the Lean index.

## Examples from companion repositories

The [companion examples](PAPER_EXAMPLES.md) are separate Lean clients. Each requires the paper’s public code at the indicated commit and the ANNS sources specified in its instructions. They are outside the main Lake targets and the module and declaration counts above. Run the linked checks in the corresponding projects. Each example records the exact conclusion covered and any extra hypotheses.

- [`SingularCurveExample.definingFunctionOfOrders`](papers/singular/README.md) uses [`ueda-type-linearization-for-singular-curves` at `9e29e417`](https://github.com/takayuki-koike-math/ueda-type-linearization-for-singular-curves/tree/9e29e4172b6a2d298f1c430183e5362017d9cbe5).
- [`DivisorNeighborhoods.VersionSeven.Examples.finiteGrowthThreshold`](papers/divisor/README.md) uses [`divisor-neighborhoods` at `a7fd736c`](https://github.com/takayuki-koike-math/divisor-neighborhoods/tree/a7fd736c3e1c14cc0ebc7c4c16f15d41d85a5a1a).
- [`ANNSExamples.Nine.nine_point_semipositive`](papers/nine/README.md) uses [`ueda-global-complete-intersections` at `385ebde5`](https://github.com/takayuki-koike-math/ueda-global-complete-intersections/tree/385ebde59ad3ff9e07451fd3d161b7154105a7a5).
