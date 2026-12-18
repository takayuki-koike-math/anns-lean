module

public import Oka.TraceReductionBoundary

/-! Equations cutting out the point set-theoretically determine the ideal family supported there throughout the chart. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceBase
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic Serre Saturation RegularSequence SiteSections Stein.Thickening LocalBase IdealFamily ProperBase
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)} {D : Thickening S B}
variable {P : Ideals S} {p : Y} (b : Atlas B) (W : Equations S p (P p))
variable (hw : W.closedAt D) (k : zeros P ⊆ {p})

include b hw k in
theorem fits : TraceChart.Fits W := by
  apply (inside_iff W.U).mpr
  intro y
  by_cases h : y = W.x
  · subst y
    exact W.eq
  · change Locality.generated (S := S) y W.list = P y.val
    have h₁ : Locality.generated (S := S) y W.list = ⊤ := by
      by_contra t
      apply h
      apply hw
      apply (generated_maximal D y W.list).mp
      intro x hx
      exact Classical.byContradiction (fun ne => t
        (Ideal.eq_top_of_isUnit_mem _ hx ((unit_iff D b x).mpr ne)))
    have h₂ : P y.val = ⊤ := by
      by_contra t
      exact h (Subtype.ext (k (show y.val ∈ zeros P from t)))
    exact h₁.trans h₂.symm
end Oka.Grauert.TraceBase
