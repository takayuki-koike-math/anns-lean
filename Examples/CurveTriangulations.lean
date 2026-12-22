import ANNS.ChapterIII.CurveNeighborhoods

/-! ANNS III.2.55–56 without a real triangulation input. -/

open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open ANNS.SimplicialStars Set Dimension
open scoped Manifold ContDiff

example (X : Type) [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ∞ X] :
    Triangulable X :=
  ANNS.ChapterIII.Triangulations.riemann_triangulable X

variable {R : LocRingSpC} {A : Set R.space} {m : ℕ}

example (h : IsComplexManifold R) (hn : PureDim R 1) (ha : AnalyticSubset R A)
    {B : Fin m → Set (vanishing R A).base}
    (hb : ∀ j, AnalyticSubset (vanishing R A).object (B j)) :
    Triangulates A (fun j => (vanishing R A).j '' B j) :=
  theorem_2_55_dimension_one h hn ha hb

example (h : IsComplexSpace R) (hd : ∀ p, localDim R p ≤ 1) (ha : AnalyticSubset R A)
    {B : Fin m → Set (vanishing R A).base}
    (hb : ∀ j, AnalyticSubset (vanishing R A).object (B j)) :
    Triangulates A (fun j => (vanishing R A).j '' B j) :=
  theorem_2_55_curves h hd ha hb

variable (h : IsComplexSpace R) (ha : AnalyticSubset R A)
    (hd : ∀ p, localDim (vanishing R A).object p ≤ 1)

include h ha hd

example : Triangulable A :=
  analytic_curve_triangulable h ha hd

example {C : Set (vanishing R A).base}
    (hb : AnalyticSubset (vanishing R A).object C) :
    Neighborhoods ((Subtype.val : A → R.space) ⁻¹' ((vanishing R A).j '' C)) :=
  analytic_pair_curves h ha hd hb

example (hc : IsCompact A) (q : ℕ) :
    Module.Finite ℤ (ANNS.AlgebraicTopology.IntegralSingularHomology A q) :=
  compact_homology_curves h ha hd hc q
