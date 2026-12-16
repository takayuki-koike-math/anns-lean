module

public import Oka.ConvexChartSheaf
public import Oka.LocalImmersion

/-! Quantitative stability of local coordinate functions via a Cauchy estimate and the analytic inverse function theorem. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Convexity
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A : Functions X} {B : Functions Y} {C : Functions Z}
variable {U V W : Opens X} {K L : Set X} {x : X} {I : Type} [Fintype I]

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

omit [FiniteDimensional ℂ E] in
theorem small_injective (L : E →L[ℂ] E) (h : ‖L‖ < 1) :
    Function.Injective (ContinuousLinearMap.id ℂ E + L) := by
  intro x y e
  by_contra ne
  have he : (x-y) + L (x-y) = 0 :=
    (map_sub (ContinuousLinearMap.id ℂ E + L) x y).trans (sub_eq_zero.mpr e)
  have hl := (L.le_opNorm (x-y)).trans_lt
    (mul_lt_mul_of_pos_right h (norm_pos_iff.mpr (sub_ne_zero.mpr ne)))
  rw [one_mul,eq_neg_of_add_eq_zero_right he,norm_neg] at hl
  exact (lt_irrefl _ hl)

theorem stability {p : E} {G : Opens E} (hp : p ∈ G) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ g : E → E, AnalyticOnNhd ℂ g G → (∀ z ∈ G, ‖g z‖ ≤ ε) →
      ∃ r : E → E, ∀ᶠ z in 𝓝 p, AnalyticAt ℂ r (z + g z) ∧ r (z + g z) = z := by
  obtain ⟨R,hR,i⟩ := Metric.isOpen_iff.mp G.isOpen p hp
  refine ⟨R/4,by positivity,?_⟩
  intro g hg h
  have d : ‖fderiv ℂ g p‖ ≤ (R/2) / R := by
    apply Complex.norm_fderiv_le_div_of_mapsTo_ball (hg.differentiableOn.mono i) _ hR
    intro z hz
    exact Metric.mem_closedBall.mpr ((dist_le_norm_add_norm (g z) (g p)).trans
      (by linarith [h p hp,h z (i hz)]))
  have e : AnalyticAt ℂ (fun z => z + g z) p := analyticAt_id.add (hg p hp)
  have hi : Function.Injective (fderiv ℂ (fun z => z + g z) p) := by
    change Function.Injective (fderiv ℂ (id + g) p)
    rw [fderiv_add differentiableAt_id (hg p hp).differentiableAt,fderiv_id]
    exact small_injective _ (d.trans_lt ((div_lt_iff₀ hR).mpr (by linarith)))
  obtain ⟨r,hr,he⟩ := inverse_germ e hi
  exact ⟨r,(e.continuousAt.tendsto.eventually hr.eventually_analyticAt).and he⟩

end
end Oka.Grauert.Convexity
