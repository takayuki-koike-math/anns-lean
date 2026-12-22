module

public import ANNSUedaBridge.HermanFractionTurn

/-! # ANNS III.3.11. The lower-height return produces a genuine fixed point. -/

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
def fixedHeight (A d : ℝ) : ℂ := 1/2 + (d*I)/A

theorem fixedHeight_im (A d : ℝ) : (fixedHeight A d).im = d/A := by
  simp [fixedHeight]

theorem fixedHeight_turn (A d : ℝ) : CircleKAM.turn (fixedHeight A d) = -(markRadius A d:ℂ) := by
  have e : CircleKAM.turn (1/2) = -1 := by
    rw [turn_formula,show (2*(Real.pi:ℂ)*I)*(1/2) = (Real.pi:ℂ)*I by ring,
      Complex.exp_pi_mul_I]
  rw [fixedHeight,angular_add,e,← periodExp_mark,periodExp,neg_one_mul]

theorem PeriodData.lift_mark (a : PeriodData A d r F J) (p : 1000*d ≤ A) :
    fixedHeight A d ∈ band (1/2) ∧ quotientLift A d F J (fixedHeight A d) = fixedHeight A d := by
  have j : fixedHeight A d ∈ band (1/2) := by
    change |(fixedHeight A d).im| ≤ 1/2
    rw [fixedHeight_im,abs_of_pos (div_pos a.height a.pos),div_le_iff₀ a.pos]
    linarith [a.height]
  have v := band_mono (show 1/2 ≤ r+3 by linarith [a.wide]) j
  have m : ¬ offMarks (markRadius A d) (CircleKAM.turn (fixedHeight A d)) := by
    rw [fixedHeight_turn]
    exact fun g => g.1 (neg_add_cancel _)
  refine ⟨j,angular_unique ?_ ?_⟩
  · rw [a.lift_turn v,a.ratio_at_mark (turn_annulus v) m,one_mul]
  apply lt_of_le_of_lt (norm_sub_le_norm_sub_add_norm_sub _
    (fixedHeight A d + (A⁻¹:ℝ)) _) _
  rw [add_sub_cancel_left,norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr a.pos)]
  have u : A⁻¹ < 1/2 := by rw [inv_eq_one_div,div_lt_iff₀ a.pos];linarith [a.tall]
  linarith [a.lift_near v]
end Herman
end
end ANNS.ChapterIII.Dynamics
