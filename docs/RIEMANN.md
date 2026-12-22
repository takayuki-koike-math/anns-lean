# Triangulation of compact Riemann surfaces

[日本語](RIEMANN.ja.md) · [Source](../ANNS/Riemann/Triangulation.lean#L73) · [Examples](../Examples/RiemannFinite.lean)

Every compact Hausdorff Riemann surface admits a finite topological triangulation. Connectedness is unnecessary. This supplement first appeared in v0.57.0. In the [bilingual index](search.html), search for `compact_riemann_triangulable`. The count of 513 numbered entries stays unchanged.

```lean
import ANNS.Riemann.Triangulation

open scoped Manifold ContDiff

example (Y : Type*) [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℂ) ∞ Y] [T2Space Y] [CompactSpace Y] :
    ANNS.SimplicialStars.Triangulable Y :=
  ANNS.Riemann.compact_riemann_triangulable Y
```

In the project root, run

```sh
lake exe cache get
lake build ANNS.Riemann.Triangulation
lake env lean Examples/RiemannFinite.lean
```

## What the proof provides

[Chapter I](../ANNS/ChapterI/TriangulatedGoodCover.lean) defines `Triangulable Y` using a homeomorphism from `Y` to the geometric realization of an abstract simplicial complex with locally finite closed faces. The [examples](../Examples/RiemannFinite.lean) extract two consequences.

- `RiemannExamples.finite_triangulation` uses compactness to show that the actual vertex set and the set of faces are both finite.
- `RiemannExamples.finite_good_cover` uses the open stars of the vertices. They cover the surface, and every nonempty intersection of one or more of them is contractible.

This construction gives a finite triangulation without prescribing subcomplexes. For compatibility with a finite family of analytic subsets in a pure-dimensional complex manifold, see the [separate proof of III.2.55](ASSUMPTIONS.md#real-analytic-triangulation). Triangulation of arbitrary smooth manifolds lies outside the scope of this result.

## Proof outline

1. [Choose radii](../ANNS/Riemann/ChooseRadii.lean) in a finite cover by coordinate discs. Real analyticity gives finitely many [critical values to avoid](../ANNS/Riemann/AnalyticLevels.lean). Each pair of boundary circles meets in finitely many points and no three circles meet.
2. [Slice each chart](../ANNS/Riemann/SlicingDirection.lean) to obtain bands between graphs. Their closures are [closed discs](../ANNS/Riemann/BandDisc.lean), even when a band narrows to a point at an end. The resulting [tiling](../ANNS/Riemann/DiscTiling.lean) has disjoint interiors and finitely many points incident to three or more faces.
3. [Mark the boundaries](../ANNS/Riemann/CommonSubdivision.lean) so that adjacent faces agree on their arcs. Split each arc at a shared midpoint, then join each half to the center of its disc. The midpoint distinguishes different arcs with the same endpoints.
4. [Glue the triangles](../ANNS/Riemann/FiniteGluing.lean) by proving that two points map to the same point of the surface exactly when their global barycentric coordinates agree.
