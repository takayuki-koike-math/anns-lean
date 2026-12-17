module

public import ANNS.ChapterI.SubmeanUniform
public import ANNS.ChapterI.SubharmonicLog

/-! # ANNS III.1.18, (110)–(111). Normalized logarithms including zeros -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000

namespace ANNS.ChapterIII.Hartogs

open Filter Set Metric
open scoped Topology NNReal Classical
open ANNS.OneVariable Real InnerProductSpace
variable {f : ℂ → ℂ} {D : Set ℂ} {z : ℂ} {R r ρ M C : ℝ}

/-- Index n corresponds to the positive exponent n+1. -/
def scaledLog (n : ℕ) (f : ℂ → ℂ) (z : ℂ) : WithBot ℝ :=
  if f z = 0 then ⊥ else ↑(Real.log ‖f z‖ / ((n+1:ℕ) : ℝ))

theorem scaledLog_lt (n : ℕ) (a : ℝ) :
    scaledLog n f z < (a : WithBot ℝ) ↔ ‖f z‖ < Real.exp a ^ (n+1) := by
  by_cases h : f z = 0
  · simp only [scaledLog,h,ite_true,norm_zero]
    exact iff_of_true (WithBot.bot_lt_coe _) (pow_pos (Real.exp_pos _) _)
  rw [scaledLog,ite_eq_right h,WithBot.coe_lt_coe,div_lt_iff₀ (by positivity),mul_comm,
    Real.log_lt_iff_lt_exp (norm_pos_iff.mpr h),Real.exp_natCast_mul]

theorem scaledLog_le (n : ℕ) (a : ℝ) :
    scaledLog n f z ≤ (a : WithBot ℝ) ↔ ‖f z‖ ≤ Real.exp a ^ (n+1) := by
  by_cases h : f z = 0
  · simp only [scaledLog,h,ite_true,norm_zero]
    exact iff_of_true bot_le (pow_pos (Real.exp_pos _) _).le
  rw [scaledLog,ite_eq_right h,WithBot.coe_le_coe,div_le_iff₀ (by positivity),mul_comm,
    Real.log_le_iff_le_exp (norm_pos_iff.mpr h),Real.exp_natCast_mul]

theorem scaledLog_le_log (n : ℕ) (hr : 0 < r) :
    scaledLog n f z ≤ (Real.log r : WithBot ℝ) ↔ ‖f z‖ ≤ r^(n+1) := by
  rw [scaledLog_le,Real.exp_log hr]

theorem scaledLog_upper (n : ℕ) (hf : ContinuousOn f D) :
    UpperSemicontinuousOn (scaledLog n f) D := by
  intro x hx a ha
  cases a with
  | bot => exact (not_lt_bot ha).elim
  | coe b =>
    filter_upwards [(hf x hx).norm.eventually (gt_mem_nhds ((scaledLog_lt n b).mp ha))]
      with y hy using (scaledLog_lt n b).mpr hy

theorem scaledLog_subharmonic (n : ℕ) (hD : IsOpen D) (hf : DifferentiableOn ℂ f D) :
    SubharmonicOn (scaledLog n f) D := by
  apply of_harmonic_locus hD (scaledLog_upper _ hf.continuousOn)
  intro x hx h
  have hn : f x ≠ 0 := fun he ↦ h (by rw [scaledLog,ite_eq_left he])
  have ha := hf.analyticAt (hD.mem_nhds hx)
  have hl := (ha.harmonicAt_log_norm hn).const_smul (c := (((n+1:ℕ) : ℝ))⁻¹)
  refine ⟨_,hl,?_⟩
  filter_upwards [ha.continuousAt.eventually_ne hn] with y hy
  simp only [scaledLog,ite_eq_right hy,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]

end ANNS.ChapterIII.Hartogs
