module

public import ANNSUedaBridge.HermanFractionUnit
public import ANNSUedaBridge.CollarLog

/-! # ANNS III.3.11. The angular logarithm with its absolute estimate. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Herman
open Renormalization CircleKAM CircleDeg1Lift Complex
open scoped ComplexConjugate
variable {D A M d s t r u v R c L : ℝ} {V W : CircleDeg1Liftˣ} {F G J K B : ℂ → ℂ}
  {z w x y a b ξ ζ η μ : ℂ} {p q i j n k m : ℕ} {e : ℤ}
def angleLog (w : ℂ) := Complex.log w / (2*(Real.pi:ℂ)*I)

theorem angle_norm : ‖2*(Real.pi:ℂ)*I‖ = 2*Real.pi := by
  rw [norm_mul,norm_mul,Complex.norm_ofNat,norm_real,Real.norm_eq_abs,
    abs_of_pos Real.pi_pos,norm_I,mul_one]

theorem angle_ne : 2*(Real.pi:ℂ)*I ≠ 0 :=
  norm_pos_iff.mp (by rw [angle_norm];positivity)

theorem turn_log (p : w ≠ 0) : CircleKAM.turn (angleLog w) = w := by
  rw [angleLog,turn_formula,mul_div_cancel₀ _ angle_ne,Complex.exp_log p]

theorem angleLog_small (p : ‖w-1‖ ≤ 1/100) : ‖angleLog w‖ ≤ 1/100 := by
  rw [angleLog,norm_div,angle_norm,div_le_iff₀ (by positivity)]
  linarith [log_estimate (p.trans (by norm_num)),Real.pi_gt_three]

theorem angular_add (z w : ℂ) :
    CircleKAM.turn (z+w) = CircleKAM.turn z * CircleKAM.turn w := by
  rw [turn_formula,turn_formula,turn_formula,mul_add,Complex.exp_add]

theorem angular_unique (p : CircleKAM.turn z = CircleKAM.turn w) (h : ‖z-w‖ < 1) :
    z = w := by
  obtain ⟨n,rfl⟩ := turn_equal p
  rw [add_sub_cancel_left] at h
  have j := (abs_re_le_norm _).trans_lt h
  rw [intCast_re] at j
  by_cases e : n = 0
  · simp [e]
  have t : 1 ≤ |(n:ℝ)| := by exact_mod_cast Int.one_le_abs e
  exact (j.not_ge t).elim
end Herman
end
end ANNS.ChapterIII.Dynamics
