import ANNS.ChapterIII.SmoothNeighborhoods

/-! III.2.56 for smooth pairs in arbitrary dimension. -/

open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open ANNS.AlgebraicTopology Set

variable {R : LocRingSpC} {A : Set R.space} {n m : ℕ}

example (h : IsComplexManifold R) (hd : PureDim R n)
    (ha : AnalyticSubset R A)
    (s : IsComplexManifold (vanishing R A).object)
    (sd : PureDim (vanishing R A).object m) : Neighborhoods A :=
  smooth_neighborhoods h hd ha s sd

example (ha : AnalyticSubset R A)
    (s : IsComplexManifold (vanishing R A).object)
    (sd : PureDim (vanishing R A).object n) {C : Set (vanishing R A).base}
    (hc : AnalyticSubset (vanishing R A).object C)
    (t : IsComplexManifold (vanishing (vanishing R A).object C).object)
    (td : PureDim (vanishing (vanishing R A).object C).object m) :
    Neighborhoods ((Subtype.val : A → R.space) ⁻¹' ((vanishing R A).j '' C)) :=
  analytic_pair_smooth ha s sd hc t td
