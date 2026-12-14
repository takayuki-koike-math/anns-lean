module

public import ANNS.ChapterI.RadialLaplacian
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Polar normalization of the shell and convergence to the Dirac measure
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

theorem profile_mass (ha : 0 < a) :
    (∫ r in Ioi (0 : ℝ),r * k a (r^2)) = 1 / 2 := by
  let g := fun r : ℝ ↦ step (r^2/a) / 2
  have h (x : ℝ) : HasDerivAt g (x * k a (x^2)) x := by
    convert! ((step_deriv (x^2/a)).comp x
      (((hasDerivAt_id' x).pow 2).div_const a)).div_const 2 using 1
    simp only [k]
    ring
  have hl : Tendsto g atTop (𝓝 (1/2)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (√(2*a))] with x hx
    unfold g
    rw [step_one ((le_div_iff₀ ha).mpr ((sqrt_le_iff.mp hx).2))]
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun x _ ↦ h x)
    (fun x hx ↦ mul_nonneg (le_of_lt hx) (div_nonneg (bump_nonneg _) ha.le)) hl]
  simp [g,step_zero (show (0:ℝ) ≤ 1 by norm_num)]

theorem shell_mass (ha : 0 < a) (c : ℂ) : ∫ x,shell a c x = π := by
  rw [← integral_add_left_eq_self (shell a c) c,
      ← Complex.integral_comp_polarCoord_symm,polarCoord_target]
  have e : (fun p : ℝ × ℝ ↦ p.1 • shell a c (c + Complex.polarCoord.symm p)) =
      fun p ↦ (p.1 * k a (p.1^2)) * (1 : ℝ) := by
    funext p
    simp only [smul_eq_mul,shell,Function.comp_apply,sqr,add_sub_cancel_left,
      Complex.norm_polarCoord_symm,sq_abs,mul_one]
  rw [e]
  change (∫ z in Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
    (z.1 * k a (z.1^2)) * (1 : ℝ) ∂(volume.prod volume)) = _
  rw [setIntegral_prod_mul (fun r ↦ r * k a (r^2)) (fun _ ↦ (1 : ℝ)),profile_mass ha,
    setIntegral_const,smul_eq_mul,Real.volume_real_Ioo,max_eq_left (by linarith [pi_pos] : 0 ≤ π - -π)]
  ring

theorem shell_int (ha : 0 < a) (c : ℂ) : Integrable (shell a c) :=
  (shell_smooth _ _).continuous.integrable_of_hasCompactSupport (shell_compact ha c)

theorem shell_nhds {V : Set ℂ} (h : V ∈ 𝓝 c) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a ∧ closedBall c (√(2*a)) ⊆ V := by
  obtain ⟨R,hR,hV⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0 : ℝ) < R^2/2 by positivity))] with a ha ha'
  refine ⟨ha,(closedBall_subset_ball ?_).trans hV⟩
  exact (sqrt_lt (by have : 0 < a := ha;positivity) hR.le).mpr (by change a < R^2/2 at ha';linarith)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f : ℂ → E}

theorem shell_limit (hf : Continuous f) (c : ℂ) :
    Tendsto (fun a : ℝ ↦ ∫ x,shell a c x • f x) (𝓝[>] 0) (𝓝 (π • f c)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let d := ε / (2*π)
  have hd : 0 < d := by unfold d;positivity
  filter_upwards [shell_nhds (hf.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hd))]
    with a ha
  have hfa : Integrable (fun x ↦ shell a c x • f x) :=
    ((shell_smooth a c).continuous.smul hf).integrable_of_hasCompactSupport
      ((shell_compact ha.1 c).smul_right)
  have hc : Integrable (fun x ↦ shell a c x • f c) := (shell_int ha.1 c).smul_const _
  rw [dist_eq_norm,show π • f c = ∫ x,shell a c x • f c by
    rw [integral_smul_const,shell_mass ha.1],← integral_sub hfa hc]
  have he : (∫ x,shell a c x * d) < ε := by
    rw [integral_mul_const,shell_mass ha.1]
    unfold d
    field_simp
    linarith
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le ((shell_int ha.1 c).mul_const d) ?_) he
  apply Eventually.of_forall
  intro x
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg (shell_nonneg ha.1 _ _)]
  by_cases h : shell a c x = 0
  · simp [h]
  exact mul_le_mul_of_nonneg_left (le_of_lt (show ‖f x - f c‖ < d by
    rw [← dist_eq_norm]
    exact ha.2 (shell_support ha.1 c (subset_closure h)))) (shell_nonneg ha.1 _ _)

end Radial

end ANNS.OneVariable
