import ANNS.ChapterIII.CompactCurveNeighborhood

/-!
# ANNS III.2.55–56 — compact curves

The ambient complex space in the second group of examples may be
noncompact and of any dimension.
-/

open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open ANNS.SimplicialStars Set
open Dimension

variable {R : LocRingSpC} {A : Set R.space} {m : ℕ}

example [CompactSpace R.space] (h : IsComplexSpace R)
    (hd : ∀ p, localDim R p ≤ 1) (ha : AnalyticSubset R A)
    {B : Fin m → Set (vanishing R A).base}
    (hb : ∀ j, AnalyticSubset (vanishing R A).object (B j)) :
    Triangulates A (fun j => (vanishing R A).j '' B j) :=
  theorem_2_55_low_dim h hd ha hb

variable (h : IsComplexSpace R) (ha : AnalyticSubset R A) (hc : IsCompact A)
    (hd : ∀ p, localDim (vanishing R A).object p ≤ 1)

include h ha hc hd

example : Triangulable A :=
  compact_analytic_triangulable h ha hc hd

example {C : Set (vanishing R A).base}
    (hb : AnalyticSubset (vanishing R A).object C) :
    Neighborhoods ((Subtype.val : A → R.space) ⁻¹' ((vanishing R A).j '' C)) :=
  analytic_pair_low_dim h ha hc hd hb

example (q : ℕ) :
    Module.Finite ℤ (ANNS.AlgebraicTopology.IntegralSingularHomology A q) :=
  compact_homology_low_dim h ha hc hd q
