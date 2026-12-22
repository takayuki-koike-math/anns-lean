# Verifying ANNS Lean

[Scope](../README.md#coverage) · [Assumptions](ASSUMPTIONS.md) · [Search](search.html) · [日本語](../README.ja.md#検証と著者について)

## Reproduce the checks

Use the `v0.88.0` tag (Lake package `0.88.0`) and record the commit ID. The `main` branch can move.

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

The library lists 730 ANNS entries with Lean declarations, including 608 marked Lean-checked, 22 partial entries and 100 definitions or notation. The first count includes the mathematical statements of III.1.37. The finder also lists the [Riemann surface supplement](RIEMANN.md), [23 Oka entries](OKA_INDEX.md) and 147 references to the notes alone.

[Chapter III §2](CHAPTER_III.md) has 168 Lean-checked results, 39 definitions or notation and two references to the notes. Its included main results require no external theorem from the [registry](external-inputs.json). [III.2.72](RESOLUTION.md) uses an ordered, locally finite resolution. A counterexample rules out a single sequence indexed by the natural numbers in full generality.

[Chapter III §3](CHAPTER_III.md#local-dynamics) has 25 Lean-checked results, three definitions, one partial entry and one reference to the notes alone.

All 12 items labelled *Question*, *Problem* or *Conjecture* are references to the notes only. They are excluded from the Lean counts. The project claims no research priority on them and does not seek to restrict independent research or publication.

## Release check for v0.88.0

The [verification record](../Verification/v0.88.0.json) covers the additions to [v0.87.0](https://github.com/takayuki-koike-math/anns-lean/commit/261e275fb5fe127d4ba31caf71fb818cb1623b88). We reused the compiled dependencies of the baseline and checked the new modules in batches. We matched the source and compiled artifact hashes, imported all 448 additions together and rebuilt both aggregate modules `ANNS.Ueda` and `ANNS`. This was an incremental verification.

- We checked the types and axiom dependencies of all 2,332 added catalog declarations through `import ANNS`.
- [Release88BatchAudit](../Verification/Release88BatchAudit.lean) traced the types and bodies of 3,763 constants through 105,909 reachable constants. Only the three standard axioms listed above were used. None of the three excluded mathematical inputs was reachable.
- The [formal spaces guide](FORMAL_SPACES.md) and its [Japanese edition](FORMAL_SPACES.ja.md) link the models, finite and formal jets, Cartan’s theorems and completion to the relevant hypotheses. The command-line tests cover 158 lookups. All 12 entries reserved for reference to the notes retain that status.

The source archive includes the reproducible verification scripts. The checks archive contains the source checksums, the incremental audit and lookup results.
