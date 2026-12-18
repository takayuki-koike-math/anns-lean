# Verification for v0.61.0

[Machine-readable record](../Verification/v0.61.0.json) · [Chapter III sources](CHAPTER_III_SOURCES.json) · [Oka sources](OKA_SOURCES.json) · [Previous checks](VERIFICATION_060.md)

## Saved builds

The Chapter III snapshot `polar-1` covers the lecture notes through III.2.95. It includes a full build, examples, dependency audits and replay of 1933 modules. We verified 2212 file hashes and checked 68 audit logs. The chapter's 56 direct Oka imports depend on 984 Oka modules in total. Their sources match byte for byte in the original Oka 0.64.0 input and the bundled Oka 0.1135.0 library.

The Oka 0.1135.0 archive contains 4,276 implementation modules. We verified 5,416 source and configuration hashes, the independent Lake build record and the offline check covering 5,413 modules and 1,141 README examples. The compiler and dependency revisions match the ANNS build.

## Incremental integration checks

We compared all 10,773 Lean files with the previously checked candidate for the same chapter using Oka 0.900.0. All 6,080 ANNS sources, including the two ANNS roots, were identical. The ANNS modules import individual Oka modules and have no dependency on the changed `Oka` root. We reused the ANNS build products and the 3,774 unchanged Oka implementation modules. For the 502 additional Oka modules, we matched the sources used for the build products against the saved Oka 0.1135.0 archive before reusing them.

Of 46 previous integration checks, 43 had unchanged sources and dependencies. We retained their results and logs, including the README example, both ANNS roots, 15 Chapter III examples and their dependency audits, and the catalog checks.

We ran four checks for this integration. We rebuilt the `Oka` root, checked the [23 selected Oka declarations](../Verification/OkaSelected.lean), compiled the new [hypercohomology example](../Examples/OkaHyper.lean) and repeated the full [combined axiom audit](../Verification/AxiomAudit.lean). This incremental verification did not repeat the full build or kernel replay of the combined library.

## Hypotheses

The [combined audit](../Verification/AxiomAudit.lean) covered 79,734 ANNS declarations and 32,708 Oka declarations. Only `propext`, `Classical.choice` and `Quot.sound` occurred. In the separate Chapter III dependency audit the sole difference, for `PointBlowup.Points.outside`, arises from traversing the sibling constructor. Both axiom sets are within the allowlist.

The [five conditional entries](ASSUMPTIONS.md) take additional hypotheses as arguments. In III.2.88 the reverse implication for a general complex space uses local extension at singular points of the reduction. The forward implication and the equivalence for smooth reductions require no such input. The Lean checks concern the formal statements. Their correspondence to the lecture notes calls for separate mathematical review.

## Finder

We checked 537 entries, 31,908 declaration locations and 4,926 preferred citation targets. The standalone finder passed 104 browser checks and the lecture page bundle passed 194. The independent modules for III.2.88 and III.2.94 contain the same lemma `Atlas.PshOn.congr` with different binder names. The index checks the two texts and links to the [first occurrence](../ANNS/ChapterIII/PshOpenAtlas.lean#L41). Parentheses distinguish the formula [III.2.(169)](../ANNS/ChapterIII/CuspTotalTransform.lean#L61) from the [numbered Grauert result III.2.169](../ANNS/ChapterIII/ProperDirectImage.lean#L43).

```sh
python3 scripts/verify.py --metadata-only
python3 scripts/search_index.py --check
```
