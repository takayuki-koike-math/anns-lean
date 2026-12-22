# Verifying ANNS Lean

[Scope](../README.md#coverage) · [Assumptions](ASSUMPTIONS.md) · [Search](search.html) · [日本語](../README.ja.md#検証と著者について)

## Reproduce the checks

Use the `v0.83.0` tag (Lake package `0.83.0`) and record the commit ID. The `main` branch can move.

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

The library lists 699 ANNS entries with Lean declarations, including 583 marked Lean-checked, 25 partial entries and 91 definitions or notation. The first count includes the mathematical statements of III.1.37. The finder also lists the [Riemann surface supplement](RIEMANN.md), [23 Oka entries](OKA_INDEX.md) and 178 references to the notes alone.

[Chapter III §2](CHAPTER_III.md) has 168 Lean-checked results, 39 definitions or notation and two references to the notes. Its included main results require no external theorem from the [registry](external-inputs.json). [III.2.72](RESOLUTION.md) uses an ordered, locally finite resolution. A counterexample rules out a single sequence indexed by the natural numbers in full generality.

[Chapter III §3](CHAPTER_III.md#local-dynamics) has 20 Lean-checked results, three definitions, four partial entries and three references to the notes alone. [III.3.12](CHAPTER_III.md#brjuno-yoccoz) gives the Brjuno–Yoccoz criterion for irrational rotation numbers. [III.3.23](CHAPTER_III.md#exterior-convergence) covers the full sequence of normalized exterior maps, the inverse maps including the chart at infinity, and the common outer annulus in part (ii). Extension across the circle and continuity of the rotation number in (ii) remain outside this release.

Items labelled *Question*, *Problem* or *Conjecture* are references to the notes only. They are excluded from the Lean counts. The project claims no research priority on them and does not seek to restrict independent research or publication.

## Release check for v0.83.0

This incremental check starts from [v0.82.0](https://github.com/takayuki-koike-math/anns-lean/commit/ddcec8b8c3adf40f864eb4d0840f4db313feca2d). We recompiled 149 new proof modules, replayed them in the Lean kernel, built both `ANNS.ChapterIII` and `ANNS`, and checked 85 examples in 13 files and the generated catalogs. The index adds 445 declarations. See the [verification report](../Verification/v0.83.0.json).

[Release83BatchAudit](../Verification/Release83BatchAudit.lean) traced 655 declarations through 157,035 reachable constants. It found only the three permitted axioms and no dependence on the three excluded inputs. Kernel replay checked 657 logical constants. Two generated congruence theorems already present in the integrated environment had identical types and proofs.

[ClosureAudit](../Verification/ClosureAudit.lean) also follows inductive constructors. Its 14 differences from Lean’s standard axiom collector are the same as in [v0.82.0](../Verification/v0.82.0.json). Both methods find only the allowed axioms. The verification script checks the names and both lists in each case.

[III.3.11](CHAPTER_III.md#herman-global) now includes both directions of the local Brjuno and global Herman criteria. They concern all maps in the indicated class at a given rotation number. The local statement fixes a positive strip width. The existence of a smooth conjugacy in the general smooth case of III.3.6 remains outside this release.

[III.2.178](CHAPTER_III.md#curve-index) now includes a classification by genus independent of the canonical degree formula (219). The related index sum still uses that formula.
