module

public import ANNS.ChapterIII.WeierstrassComplexGlobal
public import ANNS.ChapterIII.AnalyticNeighborhood

/-! # ANNS III.2.56 via the global triangulation of III.2.55 -/

@[expose] public section
noncomputable section

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry

open ANNS.ChapterII.Ringed

variable {R : LocRingSpC} {n : ℕ} {A : Set R.space}

/-- A basis of retracting neighborhoods of an analytic subset of an analytic set,
with the extension properties of III.2.56. -/
theorem analytic_pair_global (h : IsComplexManifold R) (hn : PureDim R n)
    (ha : AnalyticSubset R A) {C : Set (vanishing R A).base}
    (hb : AnalyticSubset (vanishing R A).object C) :
    Neighborhoods ((Subtype.val : A → R.space) ⁻¹' ((vanishing R A).j '' C)) :=
  analytic_pair real_triangulation h hn ha hb

/-- Integral singular homology of a compact analytic set is finitely generated in
every degree. The ambient manifold need not be compact. -/
theorem compact_homology_global (h : IsComplexManifold R) (hn : PureDim R n)
    (ha : AnalyticSubset R A) (hc : IsCompact A) (q : ℕ) :
    Module.Finite ℤ (ANNS.AlgebraicTopology.IntegralSingularHomology A q) :=
  compact_homology real_triangulation h hn ha hc q

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
