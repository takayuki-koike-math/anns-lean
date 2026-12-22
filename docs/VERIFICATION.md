# Verifying ANNS Lean

[Scope](../README.md#coverage) · [Assumptions](ASSUMPTIONS.md) · [Search](search.html) · [日本語](../README.ja.md#検証と著者について)

## Reproduce the checks

Use the `v0.87.0` tag (Lake package `0.87.0`) and record the commit ID. The `main` branch can move.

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

The library lists 710 ANNS entries with Lean declarations, including 593 marked Lean-checked, 23 partial entries and 94 definitions or notation. The first count includes the mathematical statements of III.1.37. The finder also lists the [Riemann surface supplement](RIEMANN.md), [23 Oka entries](OKA_INDEX.md) and 167 references to the notes alone.

[Chapter III §2](CHAPTER_III.md) has 168 Lean-checked results, 39 definitions or notation and two references to the notes. Its included main results require no external theorem from the [registry](external-inputs.json). [III.2.72](RESOLUTION.md) uses an ordered, locally finite resolution. A counterexample rules out a single sequence indexed by the natural numbers in full generality.

[Chapter III §3](CHAPTER_III.md#local-dynamics) has 25 Lean-checked results, three definitions, one partial entry and one reference to the notes alone.

All 12 items labelled *Question*, *Problem* or *Conjecture* are references to the notes only. They are excluded from the Lean counts. The project claims no research priority on them and does not seek to restrict independent research or publication.

## Release check for v0.87.0

We started from [v0.86.0](https://github.com/takayuki-koike-math/anns-lean/commit/a61734d66e8c827e5b32b3ac7e35ec818b00703a) and reused compiled dependencies with matching sources. We compiled the new modules, replayed them in the Lean kernel and built both `ANNS.Ueda` and `ANNS`. The [verification report](../Verification/v0.87.0.json) also records the checks of the examples and generated catalogs.

| New modules | New declarations | New example files | New examples |
| ---: | ---: | ---: | ---: |
| 70 | 449 | 3 | 16 |

[Release87BatchAudit](../Verification/Release87BatchAudit.lean) traced 813 declarations through 122,439 reachable constants. It found only the three permitted axioms and no dependence on the three excluded inputs. Kernel replay checked 814 logical constants. One equation lemma, `ANNS.ChapterIII.UedaLevi.primary.eq_1`, was already present in the imports with exactly the same type and proof. The count of new declarations in the dependency audit excludes it.

[ClosureAudit](../Verification/ClosureAudit.lean) also follows inductive constructors. Its 14 differences from Lean’s standard axiom collector are the same as in [v0.86.0](../Verification/v0.86.0.json). Both methods find only the allowed axioms. The verification script checks the names and both lists in each case.

The [seven examples for IV.8.11](../Examples/SchroederJets.lean) cover the [obstruction for a fixed jet](JETS_AND_AFFINE.md#obstruction), the comparison with an inverse representative, the possible corrections and the formal extension. Three examples compute the possibilities at degree two.

For [V.4.10](JETS_AND_AFFINE.md#affine), [five examples](../Examples/Koike410Applications.lean) use affine coordinates and [four](../Examples/Koike410Scale.lean) use the local expression of the divisor norm at infinity. Both cover the growth bounds, constancy on a smaller punctured neighborhood and the distinction by base dimension.
