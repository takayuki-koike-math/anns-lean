module

public import ANNS.ChapterIII.GradientSetBounds

/-! # ANNS III.2.57. The scalar coordinate of the gradient ratio vanishes over the zero divisor. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2270000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.GradientGraph

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5200
open Set Function Filter Topology Metric
open scoped ContDiff Topology Classical
open ANNS.ChapterIII ComplexTangent
variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    {F : E → ℂ} {p : E} {C : ℝ} {g : V → E} {b : V} {Z : Set E}
open Oka.Second
variable {T : E → ℂ} {W : Set E}
variable {w : E × (ℂ × (E →L[ℂ] ℂ))}

abbrev Pair (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] :=
  ℂ × (E →L[ℂ] ℂ)

abbrev Total (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] :=
  E × Pair E

def scalar (w : Total E) := w.2.1

def equations (F : E → ℂ) : Set (Total E) :=
  {w | scalar w • fderiv ℂ F w.1 - F w.1 • w.2.2 = 0}

def ratio (F : E → ℂ) : Set (Total E) :=
  closure (equations F \ {w | F w.1 = 0})

theorem left_analytic : AnalyticAt ℂ (@Prod.fst E (Pair E)) w :=
  (ContinuousLinearMap.fst ℂ E (Pair E)).analyticAt w

theorem right_analytic : AnalyticAt ℂ (@Prod.snd E (Pair E)) w :=
  (ContinuousLinearMap.snd ℂ E (Pair E)).analyticAt w

theorem scalar_analytic : AnalyticAt ℂ scalar w :=
  ((ContinuousLinearMap.fst ℂ ℂ (E →L[ℂ] ℂ)).analyticAt _).comp right_analytic

theorem ambient_bound (hf : AnalyticAt ℂ F w.1) (hw : w ∈ equations F) (ht : scalar w ≠ 0) :
    ‖fderiv ℂ (F ∘ (@Prod.fst E (Pair E))) w‖ ≤ ‖w.2.2‖ / ‖scalar w‖ * ‖F w.1‖ := by
  have he := congrArg norm (sub_eq_zero.mp hw)
  rw [norm_smul,norm_smul] at he
  rw [fderiv_comp w hf.differentiableAt left_analytic.differentiableAt,fderiv_fst]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_fst_le _ _ _)).trans ?_)
  rw [div_mul_eq_mul_div,le_div_iff₀ (norm_pos_iff.mpr ht),mul_comm,he,mul_comm]

variable [FiniteDimensional ℂ E]

theorem equations_analytic (hf : AnalyticAt ℂ F w.1) : AnalyticSetAt (equations F) w := by
  have hv : AnalyticAt ℂ (fun z : Total E => z.2.2) w :=
    ((ContinuousLinearMap.snd ℂ ℂ (E →L[ℂ] ℂ)).analyticAt _).comp right_analytic
  exact analytic_zeros ((scalar_analytic.smul (hf.fderiv.comp left_analytic)).sub
    ((hf.comp left_analytic).smul hv))

theorem ratio_analytic (hf : AnalyticAt ℂ F w.1) : AnalyticSetAt (ratio F) w :=
  closure_difference (equations_analytic hf) (analytic_zeros (hf.comp left_analytic))

/-- A nonzero scalar coordinate would bound the gradient by a constant
times the function on the analytic incidence set. -/
theorem scalar_zero (hf : AnalyticAt ℂ F w.1) (hw : w ∈ ratio F) (hz : F w.1 = 0) :
    scalar w = 0 := by
  by_contra hn
  let c : Total E → ℝ := fun v => ‖v.2.2‖ / ‖scalar v‖
  have hc : ContinuousAt c w := continuous_snd.snd.continuousAt.norm.div
    scalar_analytic.continuousAt.norm (norm_ne_zero_iff.mpr hn)
  have hb : ∀ᶠ v in 𝓝 w, v ∈ equations F →
      ‖fderiv ℂ (F ∘ (@Prod.fst E (Pair E))) v‖ ≤ (c w + 1) * ‖F v.1‖ := by
    filter_upwards [continuous_fst.continuousAt.eventually hf.eventually_analyticAt,
      scalar_analytic.continuousAt.eventually_ne hn,hc.eventually (gt_mem_nhds
      (lt_add_one (c w)))] with v hv ht hcv he
    exact (ambient_bound hv he ht).trans (mul_le_mul_of_nonneg_right hcv.le (norm_nonneg _))
  have h := zero_on_set (equations_analytic hf) (hf.comp left_analytic) hz
    (show 0 < c w + 1 by unfold c; positivity) hb
  apply mem_closure_iff_frequently.mp hw
  filter_upwards [h] with v hv hv'
  exact hv'.2 (hv hv'.1)

theorem scalar_order (hf : AnalyticAt ℂ F w.1) :
    ∃ m : ℕ, 0 < m ∧ ∃ C : ℝ, 0 < C ∧
      ∀ᶠ v in 𝓝 w, v ∈ ratio F → ‖scalar v‖ ^ m ≤ C * ‖F v.1‖ := by
  apply power_bound (ratio_analytic hf) (hf.comp left_analytic) scalar_analytic
  filter_upwards [continuous_fst.continuousAt.eventually hf.eventually_analyticAt]
    with v hv hm hz
  exact scalar_zero hv hm hz

end ANNS.ChapterIII.GradientGraph
