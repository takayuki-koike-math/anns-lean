# Scope and next steps

The [numbered catalog](THEOREM_INDEX.md) records the status of each entry in Chapters I–III of ANNS v1.2. The [summary](coverage-summary.json) gives the counts for this snapshot. Earlier progress reports describe the state of the library at the time of writing.

## Version 0.62.0

Version 0.62.0 adds 34 numbered entries to [Chapter III](CHAPTER_III.md), comprising 24 Lean-checked results, five conditional results and five definitions. These are III.2.96–121, 123–126, 157, 162, 165 and 174. The [offline finder](search.html) lists 571 results, including 547 ANNS entries, one Riemann surface supplement and [23 Oka results](OKA_INDEX.md).

[Oka 0.1135.0](OKA.md) retains the same 4,276 modules and imports as v0.61.0. Chapter III imports 66 directly. All 985 sources in the dependency closure match the fixed Oka 0.64.0 input. The [Oka guide](OKA.md#hypercohomology-of-complexes) and [examples](../Examples/OkaHyper.lean) explain the separate results on derived direct images and base change.

The [triangulation theorem for compact Riemann surfaces](RIEMANN.md) and the [finite good cover example](../Examples/RiemannFinite.lean) were added in v0.57.0. The bilingual search index lists the theorem as a supplement. The general triangulation input in III.2.55 remains open.

- [Chapter I](CHAPTER_I_LOOKUP.en.md) covers all 236 numbered items and 7 end exercises.
- [Chapter II](CHAPTER_II_LOOKUP.en.md) covers §§2–3 and the three end exercises. Seven entries on Siegel's theorem in §1 belong to a separate project.
- The [assumptions](ASSUMPTIONS.md) and [verification record](VERIFICATION.md) document the hypotheses and checks. Please report any discrepancy between a Lean statement and the lecture notes with the ANNS number and the full Lean name.

## Chapter III

The [numbered index](CHAPTER_III_LOOKUP.en.md) covers III.1.1–45 and III.2.1–121, 123–126, 157, 162–165, 169 and 174. III.1.37 covers the mathematical statements around (135). The [supplement](CHAPTER_III_SUPPLEMENT.md) links 66 formulas and five passages to Lean declarations.

### Remaining coverage

The first gap in §2 is **III.2.122**, the compact shrinking criterion for Čech cohomology. The [Serre duality proof](../Examples/CompactSerreDuality.lean) and [Hodge decomposition](../Examples/FlatHodgeDecomposition.lean) are available independently of that entry. The next stretch of uncovered entries starts at III.2.127. III.3.2 remains partial. In total, 109 catalog entries have no coverage claim.

The [Stein space comparison](../Examples/OkaCartanSpaces.lean) in III.2.157 uses holomorphic convexity and point separation. An equivalence with strong 1-completeness is still outside its scope. In [III.2.162](../Examples/OkaCartanDomains.lean), a different definition of pseudoconvexity would require a proof of the holomorphic hull condition. For III.2.165, Cartan A and B apply to the original structure sheaf, including nilpotents. [III.2.174](../Examples/CartanSerreFiniteness.lean) covers coherent sheaves on compact complex spaces. The normalization in III.2.167 still requires comparison with the ANNS definitions.

### Explicit assumptions

The [assumption registry](ASSUMPTIONS.md) describes ten conditional entries. The earlier five are III.2.55, 57, 71, 72 and 88. The principalization input in III.2.71 suffices for the gradient inequality in III.2.57 and formula (164).

- III.2.96, 98, 99 and 103 use the resolution input of III.2.72 for general existence of integration currents.
- [III.2.103](../Examples/SiuPotentialComparison.lean) uses III.2.118 for local potentials. The general result also assumes [analyticity at positive rational thresholds](ASSUMPTIONS.md#siu-rational-levels). The curve case has no external input.
- [III.2.113](../Examples/SingularHormander.lean) assumes [global regularization](ASSUMPTIONS.md#global-regularization) for the general singular metric estimate. A metric agreeing almost everywhere with a smooth metric needs no such input.
