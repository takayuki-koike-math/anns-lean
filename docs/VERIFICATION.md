# Verification for v0.59.0

[Machine-readable record](../Verification/v0.59.0-2026-12-18.json) · [Chapter III sources](CHAPTER_III_SOURCES.json) · [Oka sources](OKA_SOURCES.json) · [Previous checks](VERIFICATION_058.md)

## Inputs and scope

This release uses the Chapter III snapshot `lines-1`. All 1,856 hashes in its manifest matched. We checked the recorded build, replay list and 53 audit logs. The original replay covers 1,635 Chapter III files, the separate project wrapper and `Oka.FirstCoherence`. The 54 direct and 984 transitive Oka imports have exactly the same sources in the original Oka 0.64.0 dependency and the bundled Oka 0.750.0. The compiler and package revisions are pinned.

There are 197 new Chapter III modules. The changed proof of [`Principal.coprime_near`](../ANNS/ChapterIII/CoprimeSections.lean) names the first regularity argument `_ha`. Code that uses `(ha := ...)` for this argument can pass it positionally or use `(_ha := ...)`. The earlier Oka and Riemann surface sources are unchanged.

## Combined checks

We reused compiled files after checking their sources and build inputs in an isolated workspace. This included all 237 affected implementation modules from the verified snapshot and 5,545 unchanged ANNS modules. We recompiled `ANNS.ChapterIII` and `ANNS`, then checked the integration example, the catalog, the generated lookup examples, the 12 new Chapter III examples and their 12 dependency audits, and [the combined example](../Examples/DivisorResolution.lean). The earlier Cartan, Grauert, base change and Riemann surface examples passed as well.

The [combined axiom audit](../Verification/AxiomAudit.lean) checked 77,590 ANNS declarations and 27,171 Oka declarations. Only `propext`, `Classical.choice` and `Quot.sound` occurred. In the original dependency graph check, the sole difference for `PointBlowup.Points.outside` arises from traversing the sibling constructor. Both sets of axioms are within the allowlist. We used incremental verification and did not rebuild or independently replay the entire combined library.

The [four conditional entries](ASSUMPTIONS.md) state their existence hypotheses explicitly. The new bridge derives the hypothesis of III.2.57 from that of III.2.71. It leaves the existence of local principalization open. Formula (168) starts with a supplied log resolution. Lean checks these implications. Their correspondence to the notes calls for separate mathematical review.

The bilingual finder distinguishes numbered results from parenthesized equations. We checked 504 entries and 30,300 declaration locations. To reproduce the metadata checks, run these commands in the project root.

```sh
python3 scripts/verify.py --metadata-only
python3 scripts/search_index.py --check
```
