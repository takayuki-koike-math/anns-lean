module

public import Oka.CurveSelectCoordinate
public import Oka.NormalizePresentation

/-! The fixed pointed unit disc and affine charts into any scalar coordinate domain. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka Oka.Grauert Oka.Transfer Oka.Stein Oka.AnalyticSheaf
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.CurveSelection
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 121000
open AnalyticSpace AnalyticDimension AnalyticSets Constructible
open scoped ENat Topology
variable {X Y Z W : AnalyticSpace} {E F K S T : Set X} {p : X} {U : Opens X}
variable {d n : ℕ} {f : X ⟶ Y} (H : IsStein X.A)
variable {L : Type} [TopologicalSpace L] {B : Functions L} (c : Curve.Coordinate B)

abbrev ball : Set ℂ := Metric.ball 0 1

def unitChart : Curve.Coordinate (subspace ball) := Curve.domain Metric.isOpen_ball

def disc : AnalyticSpace :=
  let _ : LocallyCompactSpace ball :=
    (Metric.isOpen_ball (x := (0 : ℂ)) (ε := 1)).isOpenEmbedding_subtypeVal.locallyCompactSpace
  ofReduced unitChart.atlas

def center : disc := (⟨0,Metric.mem_ball_self zero_lt_one⟩ : ball)

theorem shrink (x : L) :
    ∃ φ : ℂ → ℂ, (∀ z, AnalyticAt ℂ φ z) ∧ Function.Injective φ ∧ φ 0 = c.t x ∧
      MapsTo φ ball (range c.t) := by
  obtain ⟨r,h,u⟩ := Metric.isOpen_iff.mp c.openMap.isOpen_range (c.t x) (mem_range_self x)
  refine ⟨fun z => c.t x + (r : ℂ) * z,fun z => ?_,?_,by simp,fun z hz => u ?_⟩
  · exact analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  · intro y z e
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr h.ne') (add_left_cancel e)
  rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos h]
  exact (mul_lt_mul_of_pos_left (show ‖z‖ < 1 by simpa [ball,Metric.mem_ball] using hz) h).trans_eq
    (mul_one _)
theorem punctured (x : disc) : (𝓝[≠] x).NeBot := by
  apply (frequently_iff_neBot (p := fun y => y ≠ x) (l := 𝓝 x)).mp
  intro e
  obtain ⟨U,h,o,t⟩ := mem_nhds_iff.mp e
  obtain ⟨y,u,w⟩ := unitChart.other (U := ⟨U,o⟩) (p := x) t
  exact h u w

end Oka.Grauert.AnalyticSpace.CurveSelection
