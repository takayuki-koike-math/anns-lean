# Verifying ANNS Lean

[Scope](../README.md#coverage) · [Assumptions](ASSUMPTIONS.md) · [Search](search.html) · [日本語](../README.ja.md#検証と著者について)

## Reproduce the checks

Use the `v0.85.0` tag (Lake package `0.85.0`) and record the commit ID. The `main` branch can move.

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

The library lists 701 ANNS entries with Lean declarations, including 588 marked Lean-checked, 22 partial entries and 91 definitions or notation. The first count includes the mathematical statements of III.1.37. The finder also lists the [Riemann surface supplement](RIEMANN.md), [23 Oka entries](OKA_INDEX.md) and 176 references to the notes alone.

[Chapter III §2](CHAPTER_III.md) has 168 Lean-checked results, 39 definitions or notation and two references to the notes. Its included main results require no external theorem from the [registry](external-inputs.json). [III.2.72](RESOLUTION.md) uses an ordered, locally finite resolution. A counterexample rules out a single sequence indexed by the natural numbers in full generality.

[Chapter III §3](CHAPTER_III.md#local-dynamics) has 25 Lean-checked results, three definitions, one partial entry and one reference to the notes alone. The two outstanding items are remarks. III.3.6 covers the real analytic case with the smooth case outstanding, and III.3.25 links only to the notes.

Items labelled *Question*, *Problem* or *Conjecture* are references to the notes only. They are excluded from the Lean counts. The project claims no research priority on them and does not seek to restrict independent research or publication.

## Release check for v0.85.0

We started from [v0.84.0](https://github.com/takayuki-koike-math/anns-lean/commit/75a341bfa2f583ed55e10b301a73277cf9b9b8fc) and reused compiled dependencies with matching sources. We compiled the new proof modules, replayed them in the Lean kernel and built both `ANNS.ChapterIII` and `ANNS`. The [verification report](../Verification/v0.85.0.json) also records the checks of the examples and generated catalogs.

| New proof modules | New declarations | Example files | Examples |
| ---: | ---: | ---: | ---: |
| 33 | 101 | 1 | 3 |

[Release85BatchAudit](../Verification/Release85BatchAudit.lean) traced 120 declarations through 79,657 reachable constants. It found only the three permitted axioms and no dependence on the three excluded inputs. Kernel replay checked 120 logical constants.

[ClosureAudit](../Verification/ClosureAudit.lean) also follows inductive constructors. Its 14 differences from Lean’s standard axiom collector are the same as in [v0.84.0](../Verification/v0.84.0.json). Both methods find only the allowed axioms. The verification script checks the names and both lists in each case.

[III.3.27 and III.3.30](CHAPTER_III.md#siegel-compacta) apply to each compactum obtained in the proof of III.3.18 for an irrational rotation angle. The proof uses the approximations recorded by `DiscLimit` to derive [equation (266)](../ANNSUedaBridge/PerezComparison266.lean).

The [examples](../Examples/PerezBoundaryDynamics.lean) check each theorem separately, then obtain the two conclusions for the same compactum starting with an admissible domain and a multiplier with irrational rotation angle. III.3.30 works for every exterior conformal map and every representative of its almost everywhere boundary values.
