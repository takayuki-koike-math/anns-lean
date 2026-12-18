# Verification of ANNS Lean v0.56.0

The checks on 18 December 2026 used Lean 4.37.0-rc1 and the [pinned dependencies](../lake-manifest.json). The [machine-readable report](../Verification/v0.56.0-2026-12-18.json) lists the compiled modules, checks, examples and external inputs. See also the [v0.55.0 record](VERIFICATION_055.md) and [Oka source manifest](OKA_SOURCES.json).

## What was checked

- This was an incremental check. The combined library contains 8,783 modules including the ANNS and Oka roots. The previous build supplied 5,020 unchanged ANNS modules and 3,229 Oka modules, including the Oka root.
- The fixed Chapter III snapshot supplied 532 additional implementation modules. We reused compiled files for 492 whose sources and dependencies matched. One development source, `CoprimeSections`, had changed since the snapshot. We recompiled the release copy and 39 downstream modules in isolation, then rebuilt the two entry modules `ANNS.ChapterIII` and `ANNS`.
- The [Chapter III source record](CHAPTER_III_SOURCES.json) identifies the 984 Oka modules used through 54 direct imports. Their source hashes agree between the Oka 0.64.0 build input and the complete 0.640.0 library distributed here.
- The earlier kernel replay in the fixed Chapter III snapshot covered all 1,437 matching implementation files. The source match excludes the snapshot’s two entry modules. The verification archive preserves that earlier replay log and summary separately. No full kernel replay was run on the combined release.
- Lean checked the generated catalog, the Chapter III citation files and the [integration test](../Verification/Integration.lean). The 113 numbered entries in Chapter III refer to 5,682 distinct declarations. The 49 supplementary references bring the combined total to 6,355.
- All 14 new example files and the two existing Oka examples were run. The other 290 examples retain the earlier checks. The 14 new dependency audits checked 187 source relationships. The Oka declarations were also tested alongside ANNS declarations in a separate import test.

## Assumptions

The [axiom audit](../Verification/AxiomAudit.lean) checked 75,405 ANNS declarations and 25,994 Oka declarations. It permits only `propext`, `Classical.choice` and `Quot.sound`. All declarations passed.

The [Chapter III graph check](../Verification/ClosureAudit.lean) additionally follows references from inductive types to all their constructors. Its only difference from Lean’s axiom collector is the one recorded in v0.55.0. For `PointBlowup.Points.outside`, Lean reports no axioms. The graph reaches `Points.above` and `Direction` through `Points` and reports the same three permitted axioms. The verification script checks the name and both lists.

An explicit argument of a theorem does not appear in the axiom audit. The [assumptions guide](ASSUMPTIONS.md) explains the inputs to III.2.55, III.2.57 and formula (164), and what is given in III.2.56. Lean verifies statements under their formal hypotheses. Correspondence with [the notes](source.json) requires separate mathematical review.

## Run the full checks

With Git, Elan and Python 3.11 or later, run these commands from a fresh checkout. The last command checks all examples and audits, including those retained from earlier builds.

```sh
python3 scripts/verify.py --metadata-only
python3 scripts/search_index.py --check
lake exe cache get
lake build --wfail
python3 scripts/verify.py --skip-build --jobs 1
```

To replay a module separately after building, run `lake env leanchecker -v ANNS.ChapterIII.ProperDirectImage`. To use just the two results on coherent sheaves, see the [short example](../README.md).
