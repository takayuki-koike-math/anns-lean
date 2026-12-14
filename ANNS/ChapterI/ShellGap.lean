module

public import ANNS.ChapterI.ShellIncreasing

/-! # Removing the truncations and testing against differences of potentials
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

theorem clipped_limit (hv : LocallyIntegrableOn v Ω) (h : Represents Ω v u) (ha : 0 < a)
    (hs : disk a z ⊆ Ω) :
    Tendsto (fun n : ℕ ↦ mean a (clip (-(n:ℝ)) u) z) atTop (𝓝 (mean a v z)) := by
  have he := (ae_restrict_iff' Ω.isOpen.measurableSet).mp h.2
  unfold mean
  apply Tendsto.const_mul
  apply tendsto_integral_of_dominated_convergence (fun y ↦ ‖shell a z y * v y‖)
    (fun _ ↦ (shell_clip_int (h.1.upper.mono hs) ha _).aestronglyMeasurable)
    (mean_int hv ha hs).norm
  · intro n
    filter_upwards [he] with y hy
    by_cases h' : y ∈ disk a z
    · have e : u y = (v y : WithBot ℝ) := hy (hs h')
      rw [clip_coe e,norm_mul,norm_mul,Real.norm_eq_abs (max _ _),Real.norm_eq_abs (v y)]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact abs_le.mpr ⟨(neg_abs_le _).trans (le_max_right _ _),
        max_le ((neg_nonpos.mpr (Nat.cast_nonneg _)).trans (abs_nonneg _)) (le_abs_self _)⟩
    simp [image_eq_zero_of_notMem_tsupport (show y ∉ tsupport (shell a z)
      from fun e ↦ h' (shell_support ha z e))]
  · filter_upwards [he] with y hy
    by_cases h' : y ∈ disk a z
    · have e : u y = (v y : WithBot ℝ) := hy (hs h')
      apply tendsto_const_nhds.congr'
      filter_upwards [eventual_clip (show u y ≠ ⊥ by rw [e];exact WithBot.coe_ne_bot)] with n hn
      simp [hn,realPart,e]
    simp [image_eq_zero_of_notMem_tsupport (show y ∉ tsupport (shell a z)
      from fun e ↦ h' (shell_support ha z e))]

theorem increasing (hv : LocallyIntegrableOn v Ω) (hu : Represents Ω v u)
    (ha : 0 < a) (h : a ≤ d) (hs : disk d z ⊆ Ω) :
    mean a v z ≤ mean d v z :=
  le_of_tendsto_of_tendsto (clipped_limit hv hu ha ((disk_mono h).trans hs))
    (clipped_limit hv hu (ha.trans_le h) hs)
    (Eventually.of_forall fun _ ↦ clipped_mono hu.1 ha h hs _)

theorem positive_on_gap (hv : LocallyIntegrableOn v Ω) (hu : Represents Ω v u)
    (ha : 0 < a) (h : a ≤ d) (hs : disk d z ⊆ Ω) :
    0 ≤ ∫ x,v x * Δ (gap a d z) x := by
  rw [integral_gap_lap hv ha h hs]
  exact mul_nonneg (by positivity) (sub_nonneg.mpr (increasing hv hu ha h hs))

theorem L_flat (ha : 0 < a) : L a 0 = L a a := by
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := a) (fun x _ ↦ L_deriv ha x) ((slope_smooth ha).continuous.intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le ha.le] at e
  have h : (∫ x in Ioc 0 a,slope a x) = 0 := setIntegral_eq_zero_of_forall_eq_zero fun _ hx ↦
    slope_zero ha hx.2
  exact (sub_eq_zero.mp (e.symm.trans h)).symm

theorem gap_pos (ha : 0 < a) (z : ℂ) : 0 < gap a (4*a) z z := by
  have hd : 0 < 4*a := by positivity
  have e : L a 0 ≤ L a (2*a) := L_mono ha (by positivity)
  have g : L a (4*a) ≤ L (4*a) 0 := by
    rw [L_flat hd];exact L_scale ha (by linarith) _
  have h : L a (2*a) < L a (4*a) := by
    rw [L_log ha le_rfl,L_log ha (by linarith : 2*a ≤ 4*a)]
    exact log_lt_log (by positivity) (by linarith)
  simpa [gap,potential,sqr] using sub_pos.mpr (e.trans_lt (h.trans_le g))

def mass (a : ℝ) := ∫ z,gap a (4*a) 0 z

theorem gap_mass (a : ℝ) (c : ℂ) : ∫ x,gap a (4*a) c x = mass a := by
  rw [← integral_add_left_eq_self _ c,mass]
  simp only [gap,Pi.sub_apply,potential,Function.comp_apply,sqr,add_sub_cancel_left,sub_zero]

theorem mass_pos (ha : 0 < a) : 0 < mass a := by
  have h : a ≤ 4*a := by linarith
  have hc := (gap_smooth ha (ha.trans_le h) 0).continuous
  exact (integral_pos_of_integrable_nonneg_ne_zero hc
    (hc.integrable_of_hasCompactSupport (gap_compact ha h 0))
    (gap_nonneg ha h 0) (gap_pos ha 0).ne')

end Radial

end ANNS.OneVariable
