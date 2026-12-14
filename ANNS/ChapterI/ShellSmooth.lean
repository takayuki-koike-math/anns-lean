module

public import ANNS.ChapterI.ShellGap

/-! # The positive differences of two logarithmic potentials form an approximate identity
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
open Set Function Topology Filter
open scoped Classical

namespace ANNS.OneVariable

open InnerProductSpace MeasureTheory Real Metric
open scoped Topology ContDiff Laplacian
variable {U : Set ℂ} {u : ℂ → WithBot ℝ} {v : ℂ → ℝ} {c z w : ℂ} {r b R : ℝ}

namespace Radial
variable {a d t : ℝ}

open TopologicalSpace
variable {Ω : Opens ℂ}

def smooth (a : ℝ) (v : ℂ → ℝ) (z : ℂ) :=
  (mass a)⁻¹ * ∫ x,gap a (4*a) z x * v x

theorem gap_int (ha : 0 < a) (z : ℂ) : Integrable (gap a (4*a) z) :=
  (gap_smooth ha (by positivity) _).continuous.integrable_of_hasCompactSupport
    (gap_compact ha (by linarith) _)

theorem smooth_bound {B : ℝ} (ha : 0 < a)
    (h : ∀ x ∈ disk (4*a) z,‖v x‖ ≤ B) : ‖smooth a v z‖ ≤ B := by
  have hm := mass_pos ha
  rw [smooth,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ (mass a)⁻¹),
    inv_mul_le_iff₀ hm,← gap_mass a z,← integral_mul_const]
  apply norm_integral_le_of_norm_le ((gap_int ha z).mul_const B)
  apply Eventually.of_forall
  intro x
  by_cases hx : x ∈ disk (4*a) z
  · rw [norm_mul,Real.norm_of_nonneg (gap_nonneg ha (by linarith : a ≤ 4*a) z x)]
    exact mul_le_mul_of_nonneg_left (h _ hx) (gap_nonneg ha (by linarith) _ _)
  have h' : x ∉ tsupport (gap a (4*a) z) := fun h ↦ hx (gap_support ha (by linarith) z h)
  simp [image_eq_zero_of_notMem_tsupport h']

theorem smooth_const (ha : 0 < a) (z : ℂ) (c : ℝ) : smooth a (fun _ ↦ c) z = c := by
  rw [smooth,integral_mul_const,gap_mass,inv_mul_cancel_left₀ (mass_pos ha).ne']

theorem small_gap (R : ℝ) (hr : 0 < R) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ),0 < a ∧ √(2 * (4*a)) < R := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show 0 < R^2/8 by positivity))] with a ha he
  have h : 0 < a := ha
  exact ⟨h,(sqrt_lt (by positivity) hr.le).mpr (by change a < R^2/8 at he;linarith)⟩

theorem smooth_limit (hv : Continuous v) (z : ℂ) :
    Tendsto (fun a ↦ smooth a v z) (𝓝[>] 0) (𝓝 (v z)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨R,hR,h⟩ := Metric.mem_nhds_iff.mp (hv.continuousAt.preimage_mem_nhds
    (ball_mem_nhds (v z) (half_pos hε)))
  filter_upwards [small_gap R hR] with a ha
  have hi : Integrable (fun x ↦ gap a (4*a) z x * v x) := ((gap_smooth ha.1 (by linarith [ha.1] : 0 < 4*a) z).continuous.mul hv).integrable_of_hasCompactSupport (μ := volume)
    (gap_compact ha.1 (by linarith) z).mul_right
  have e : smooth a v z - v z = smooth a (fun x ↦ v x - v z) z := by
    unfold smooth
    simp_rw [mul_sub]
    rw [integral_sub hi ((gap_int ha.1 z).mul_const _),integral_mul_const,gap_mass,mul_sub,
      inv_mul_cancel_left₀ (mass_pos ha.1).ne']
  rw [dist_eq_norm,e]
  apply lt_of_le_of_lt (smooth_bound ha.1 _) (half_lt_self hε)
  intro x hx
  rw [← dist_eq_norm]
  exact le_of_lt (show dist (v x) (v z) < ε/2 from h ((closedBall_subset_ball ha.2) hx))

theorem smooth_measurable (ha : 0 < a) (hv : Continuous v) :
    StronglyMeasurable (smooth a v) := by
  have h : Continuous (fun p : ℂ × ℂ ↦ gap a (4*a) p.1 p.2 * v p.2) := by
    have e : ∀ z x,gap a (4*a) z x = gap a (4*a) 0 (x-z) := by
      intro z x
      simp only [gap,Pi.sub_apply,potential,Function.comp_apply,sqr,sub_zero]
    rw [show (fun p : ℂ × ℂ ↦ gap a (4*a) p.1 p.2 * v p.2) =
      fun p ↦ gap a (4*a) 0 (p.2-p.1) * v p.2 from funext fun p ↦ congrArg (· * v p.2) (e _ _)]
    exact ((gap_smooth ha (by positivity) _).continuous.comp
      (continuous_snd.sub continuous_fst)).mul (hv.comp continuous_snd)
  exact stronglyMeasurable_const.mul (h.stronglyMeasurable.integral_prod_right' (ν := volume))

theorem smooth_pairing {g : ℂ → ℝ} (hv : Integrable v) (hg : Continuous g)
    (hs : HasCompactSupport g) :
    Tendsto (fun a ↦ ∫ x,v x * smooth a g x) (𝓝[>] 0) (𝓝 (∫ x,v x * g x)) := by
  obtain ⟨B,hB⟩ := hg.bounded_above_of_compact_support hs
  refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖v x‖ * B) ?_ ?_
    (hv.norm.mul_const _) ?_
  · filter_upwards [self_mem_nhdsWithin] with a ha using
      hv.aestronglyMeasurable.mul (smooth_measurable ha hg).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with a ha
    exact Eventually.of_forall fun x ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (smooth_bound ha (fun y _ ↦ hB y)) (norm_nonneg _)
  · exact Eventually.of_forall fun x ↦ (smooth_limit hg x).const_mul _

end Radial

end ANNS.OneVariable
