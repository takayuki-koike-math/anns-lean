# Verification for v0.60.0

[Machine-readable record](../Verification/v0.60.0.json) · [Chapter III sources](CHAPTER_III_SOURCES.json) · [Oka sources](OKA_SOURCES.json) · [Previous checks](VERIFICATION_059.md)

## Inputs and reuse

The [v0.59.0 checks](VERIFICATION_059.md) cover the unchanged ANNS modules, including Chapter III through III.2.72 and the compact Riemann surface supplement. All 984 Oka dependencies of Chapter III have the same hashes as before.

The Oka 0.900.0 snapshot contains 3,774 implementation modules. All 3,471 from v0.59.0 are unchanged. We verified the 4,679 source and configuration hashes, the independent Lake build and the offline run covering 4,676 modules and 906 README examples. The compiler and dependency revisions match.

We checked the matching inputs and reused compiled modules in a separate workspace. We rebuilt the Oka root, checked the 18 [selected declarations](../Verification/OkaSelected.lean), the [generic base change example](../Examples/OkaGeneric.lean), the README snippet and the earlier Oka and Riemann examples. This incremental check did not repeat the full build or replay the entire combined library.

The [combined audit](../Verification/AxiomAudit.lean) covered 77,590 ANNS declarations and 28,884 Oka declarations. Only `propext`, `Classical.choice` and `Quot.sound` occurred. See the [explicit hypotheses](ASSUMPTIONS.md) for the four conditional Chapter III entries. The [stratified version of base change](OKA.md) concerns further base changes after the initial pullback to a stratum.

We checked all 509 entries in the finder and 30,305 declaration locations. The printed statements and their formal counterparts require separate mathematical review.

```sh
python3 scripts/verify.py --metadata-only
python3 scripts/search_index.py --check
```

