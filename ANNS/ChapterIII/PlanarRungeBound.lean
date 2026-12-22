module

public import ANNS.ChapterIII.PlanarRungeSlope

/-! # ANNS III.2, p. 518. Local uniform bounds for divided differences on a compact set. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 5200

open Function Filter Set Metric
open scoped Topology Classical ComplexConjugate
open scoped ContinuousMap
namespace ANNS.ChapterIII.PlanarRunge

variable {z w a b : ℂ} {U V : Set ℂ} {f g : ℂ → ℂ} {r : ℝ}

variable {K : Set ℂ} {c : ℂ}

theorem bound (hK : IsCompact K) (hf : AnalyticOnNhd ℂ f K) (ha : AnalyticAt ℂ f a) :
    ∃ C : ℝ,0 < C ∧ ∀ᶠ z in 𝓝 a,∀ t ∈ K, ‖dslope f z t‖ ≤ C := by
  obtain ⟨L,S,hs,hl⟩ := ha.hasStrictDerivAt.hasStrictFDerivAt.exists_lipschitzOnWith
  obtain ⟨r,hr,hu⟩ := Metric.mem_nhds_iff.mp hs
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  let B := |M| + (‖f a‖+1)
  have hb : 0 ≤ B := by unfold B; positivity
  let C := ‖deriv f a‖+1 + L + B/(r/2)
  have hC : 0 < C := by unfold C; positivity
  have hd : ∀ᶠ z in 𝓝 a, ‖deriv f z‖ < ‖deriv f a‖ + 1 :=
    ha.deriv.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))
  have hh : ∀ᶠ z in 𝓝 a, ‖f z‖ < ‖f a‖ + 1 :=
    ha.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))
  have hc : 0 ≤ B/(r/2) := by positivity
  have hc' : 0 ≤ (L:ℝ) := L.coe_nonneg
  refine ⟨C,hC,?_⟩
  filter_upwards [hd,hh,ball_mem_nhds a (half_pos hr)] with z hz hz' hm
  intro t ht
  unfold C
  by_cases he : t = z
  · subst t
    rw [dslope_same]
    linarith
  rw [dslope_of_ne _ he,slope_def_field,norm_div]
  have htp := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  by_cases h : t ∈ ball a r
  · have hn := hl.norm_sub_le (hu h) (hu (ball_subset_ball (half_le_self hr.le) hm))
    exact ((div_le_iff₀ htp).mpr hn).trans (by linarith [norm_nonneg (deriv f a)])
  have ht' : r/2 ≤ ‖t-z‖ := by
    rw [mem_ball,not_lt] at h
    rw [mem_ball] at hm
    rw [← dist_eq_norm]
    linarith [dist_triangle t z a]
  have hn : ‖f t - f z‖ ≤ B := (norm_sub_le _ _).trans
    (add_le_add ((hM _ ht).trans (le_abs_self _)) hz'.le)
  exact (div_le_div₀ hb hn (half_pos hr) ht').trans (by linarith [norm_nonneg (deriv f a)])

end ANNS.ChapterIII.PlanarRunge
