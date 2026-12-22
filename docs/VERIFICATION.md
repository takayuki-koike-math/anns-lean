# Verifying ANNS Lean

[Scope](../README.md#coverage) · [Assumptions](ASSUMPTIONS.md) · [Search](search.html) · [日本語](../README.ja.md#検証と著者について)

## Reproduce the checks

The development branch is `main` (Lake package `0.81.0-dev`). Record the Git commit for the checkout you test. The branch can move.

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

The library lists 698 ANNS entries with Lean declarations, including 580 marked Lean-checked, 27 partial entries and 91 definitions or notation. The first count includes the mathematical statements of III.1.37. The finder also lists the [Riemann surface supplement](RIEMANN.md), [23 Oka entries](OKA_INDEX.md) and 179 references to the notes alone.

[Chapter III §2](CHAPTER_III.md) has 168 Lean-checked results, 39 definitions or notation and two references to the notes. Its included main results require no external theorem from the [registry](external-inputs.json). [III.2.72](RESOLUTION.md) uses an ordered, locally finite resolution. A counterexample rules out a single sequence indexed by the natural numbers in full generality.

[Chapter III §3](CHAPTER_III.md#local-dynamics) has 17 Lean-checked results, three definitions, six partial entries and four references to the notes alone. [III.3.12](CHAPTER_III.md#brjuno-yoccoz) gives the Brjuno–Yoccoz criterion for irrational rotation numbers. [III.3.23](CHAPTER_III.md#exterior-convergence) covers subsequential convergence of exterior maps and locally uniform convergence of their inverses at finite points.

Items labelled *Question* or *Problem* are references to the notes only. They are excluded from the Lean counts. The project claims no research priority on them and does not seek to restrict independent research or publication.
