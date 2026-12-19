# Verification of ANNS Lean v0.62.0

Verified on 2026-12-19 against [v0.61.0](VERIFICATION_061.md) at commit `6a26968c859ee6f04a1d9d6ac94eab628eafc8aa`. The [machine-readable record](../Verification/v0.62.0.json) lists the compiler, dependency revisions, audit results and log digests. The release checks archive contains the logs, source hashes and chapter verification records.

## What Lean checked

The [combined audit](../Verification/AxiomAudit.lean) traversed 88,516 declarations under `ANNS` and 32,708 under `Oka`, including generated declarations. The only allowed axioms were `propext`, `Classical.choice` and `Quot.sound`. A proof can take an additional mathematical theorem as an explicit argument. Ten numbered entries have such arguments, listed under [assumptions](ASSUMPTIONS.md). Formula (164) shares the input to III.2.57.

For [III.2.103](SIU_POTENTIAL_COMPARISON.ja.md), III.2.118 now supplies the local potentials. The main result still takes resolution and analyticity at positive rational thresholds. [III.2.113](SINGULAR_HORMANDER.ja.md) assumes global regularization. Lean verification applies to the formal statements. Their correspondence with ANNS requires separate mathematical review.

## Chapter III and Oka

The Chapter III archive `hodge-1` has SHA-256 `625e7d910f1cd5427644cd933e3edfcca1a95ab2788d4be3875b0517f33e62bb`. Its build reached the chapter root. The chapter checks covered 3,120 modules including the standalone wrapper and `Oka.FirstCoherence`. The incremental kernel check replayed 445 modules. It reused 2,675 results from `currents-1` after comparing sources, compiled objects and dependencies. Of 200 example and verification files, 28 were checked again and 172 retained their previous results. We checked all 100 audit logs. The chapter closure check records one difference for `PointBlowup.Points.outside`. The graph traversal reports the three permitted axioms, while the standard traversal reports none.

The bundled Oka library is unchanged from v0.61.0. Its 4,276 implementation modules and the root match Oka 0.1135.0. The chapter imports 66 modules directly and uses 985 with transitive dependencies. Each of those 985 files matches the Oka 0.64.0 input used in the separate chapter build. See [chapter sources](CHAPTER_III_SOURCES.json) and [Oka sources](OKA_SOURCES.json).

## Combined package

We matched all 3,117 Chapter III implementation modules to the chapter build and reused the previously checked base libraries. We recompiled the public roots `ANNS.ChapterIII` and `ANNS`. We checked [integration examples](../Verification/Integration.lean), [Chapter III citations](../Verification/ChapterIIICheck.lean), [the catalog](../Verification/CatalogCheck.lean) and the combined axiom audit. The Oka root and eight checks with unchanged sources and dependencies retain their previous results. This release used incremental verification. We did not repeat a full clean build or kernel replay of the entire combined package.

## Search and references

The index covers 547 ANNS entries, the compact Riemann surface supplement and 23 selected Oka entries. We checked 36,715 declaration locations and 5,189 preferred citations. Browser tests passed in English and Japanese for the offline finder (214 cases) and the lecture update (290 cases). Parentheses distinguish the Lelong number in formula (174) from Cartan–Serre finiteness in III.2.174.

```sh
python3 scripts/verify.py --metadata-only
python3 scripts/search_index.py --check
```

