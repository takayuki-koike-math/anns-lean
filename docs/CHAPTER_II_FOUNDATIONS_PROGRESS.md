# Chapter II foundations — v0.43.0

This work supplements the general de Rham comparison in
[Chapter I](I8_GENERAL_DE_RHAM_PROGRESS.md). Existing source files and proved
results remain intact. No mathematical input is added. The
[numbered index](THEOREM_INDEX.md) is authoritative about completion and gaps.

| ANNS item | New result or definition |
| --- | --- |
| II.2.4 | The Appendix's strictly positive diagonal shift derives the real and integer graph criteria from the proved full Perron–Frobenius theorem. |
| II.3.1–2 | Actual opposite-category operations and the canonical double-opposite equivalence, including object and morphism formulas. |
| II.3.12–13 | Both universal-arrow definitions and the unique compatible isomorphism. |
| II.3.15–17 | The chosen universal arrows construct a functor and actual adjunction; unit, counit, naturality and the free-module basis formulas are proved. |
| II.3.18–21 | Directed sets, cofinal subsets, actual transition-system functors, canonical cofinal limit isomorphisms, reverse-inclusion open neighborhoods and the equivalence with filtered thin categories. |
| II.3.26 | All three mini-exercise clauses: initial/terminal diagram objects and the greatest-index case, including the actual universal maps. |
| II.3.27 | The actual kernel submodule and quotient by the range have the categorical equalizer/coequalizer universal properties. |
| II.3.30 | The actual module of pairs satisfying `f(x) = g(y)` is the fiber product, with explicit projections and universal map. |
| II.3.37 | The actual image/preimage/universal-image adjunctions, the three valid set identities, and the two-point counterexample to image preserving intersections. |

II.3.34–36 were **already proved before this release**. The additions retain
those APIs and supply explicit double-projection/inclusion formulas, the actual
filtered-limit comparison isomorphism, and the preserved universal cones and
cocones. They are not counted as newly completed numbered items.

The new examples are
[GraphShiftExercises](../Examples/GraphShiftExercises.lean),
[CategoryUniversalConstructions](../Examples/CategoryUniversalConstructions.lean)
and [FilteredSystemsAndAdjunctions](../Examples/FilteredSystemsAndAdjunctions.lean).

## Appendix and proof choices

II.2.4 follows Appendix pp. 871–872. The shift is explicitly
`1 + sum_i |A_ii|`. It preserves the graph conditions and shifts the whole
greatest-eigenvalue predicate; normalization, positivity and geometric
simplicity are transferred from the proved theorem. Integer witnesses use
the existing rational approximation, denominator clearing and adjugate-kernel
construction.

II.3.2 follows pp. 872–873. The source's identification of a category with its
double opposite is expressed as the canonical equivalence of Lean's tagged
types, with the original objects and morphisms tracked in both directions.

II.3.26 follows pp. 873–875. The limit lift and colimit descent are exactly
the corresponding component at the distinguished object. A greatest element
suffices for part (iii); directedness is unnecessary in that case.

II.3.37 follows pp. 876–877. The two adjunctions are actual mathlib adjunctions
of powerset categories. The counterexample is the constant map from `Bool`
to `Unit`, with the two singleton subsets. The three valid identities are
proved for arbitrary index types, including the empty type.

## Remaining nearby work

This is not a completion claim for Chapter II. II.2.3 specifically asks for
the cited KUed2 proof route; that route has not been checked or claimed.
II.3.28–29, the nonexistence of a smooth-manifold equalizer for the crossing
`xy = 0`, remain unimplemented. Appendix pp. 875–876 gives the two lifted
coordinate curves and the submersion argument; no such conclusion is assumed
as an external input. Other earlier definitions and later sheaf results retain
their individually recorded scopes in the index.
