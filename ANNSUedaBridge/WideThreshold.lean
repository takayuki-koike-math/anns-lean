module

public import ANNSUedaBridge.WideEstimate

/-! # ANNS III.3.11. Uniform closeness on half the band and a sufficient extension width. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace CircleKAM
open Brjuno
variable {θ A B C M R r s d q k x y : ℝ} {n j i m : ℕ}
open Complex Renormalization MeasureTheory
open scoped ComplexConjugate
variable {z w : ℂ} {F G H U : ℂ → ℂ} {l p : ℤ}
variable {f H₀ X : CircleDeg1Lift}
variable {V : CircleDeg1Liftˣ} {W : ℝ}

variable {t ν ε : ℝ}

theorem Wide.half (a : Wide V F θ r) (h : 2 ≤ r) (hz : z ∈ band (r/2)) :
    ‖F z - (z+θ)‖ ≤ 48*Real.exp (-r) := by
  have m : z ∈ band (r-r/2) := by rwa [show r-r/2=r/2 by ring]
  apply (a.near (by linarith : 1 ≤ r/2) m).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 48)
  apply (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp r] : r ≤ Real.exp r)
    (Real.exp_pos _).le).trans
  rw [← Real.exp_add,Real.exp_le_exp]
  nlinarith [Real.pi_gt_three]

def wideWidth (ν ε : ℝ) := max 2 (max (2*ν) (49-Real.log ε))

theorem Wide.small (a : Wide V F θ r) (l : 0 < ε) (h : wideWidth ν ε ≤ r)
    (hz : z ∈ band ν) : ‖F z - (z+θ)‖ < ε := by
  obtain ⟨v,t⟩ := max_le_iff.mp h
  obtain ⟨c,b⟩ := max_le_iff.mp t
  apply (a.half v (band_mono (by linarith) hz)).trans_lt
  rw [← Real.log_lt_log_iff (by positivity : 0 < 48*Real.exp (-r)) l,
    Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp]
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 48)]

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
