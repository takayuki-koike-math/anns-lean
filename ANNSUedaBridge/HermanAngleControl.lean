module

public import ANNSUedaBridge.HermanAngleDerivative

/-! # ANNS III.3.11. Quantitative control of the derivative of the angular correction. -/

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
theorem Spacious.term_bound (a : Spacious A d r) (i : z ∈ band 4) :
    ‖angularTerm A d z‖ ≤ 1/d := by
  rw [angularTerm,norm_div,norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos a.pos]
  rw [div_le_div_iff₀ (mul_pos a.pos (norm_pos_iff.mpr (a.weight_ne i))) a.height,
    one_mul,mul_comm]
  exact a.weight_control i

def angleError (A d : ℝ) (z : ℂ) := correctionAngle A d (-z) - correctionAngle A d z

theorem Spacious.error_diff (a : Spacious A d r) (i : z ∈ band 4) :
    HasDerivAt (angleError A d) (angularTerm A d (-z)+angularTerm A d z) z := by
  have h := ((a.correction_diff (band_neg i)).comp z (hasDerivAt_id' z).neg).sub
    (a.correction_diff i)
  rw [neg_mul_neg,mul_one,sub_neg_eq_add] at h
  exact h

theorem Spacious.angle_diff (a : Spacious A d r) (i : z ∈ band 4) :
    HasDerivAt (discAngle A d) (1/(A:ℂ)+
      (angularTerm A d (-z)+angularTerm A d z)) z := by
  rw [show discAngle A d = fun t => t/A + angleError A d t from
    funext fun t => by rw [discAngle,angleError,add_sub_assoc]]
  exact ((hasDerivAt_id' z).div_const (A:ℂ)).add (a.error_diff i)

theorem Spacious.error_le (a : Spacious A d r) (i : z ∈ band 4) :
    ‖deriv (angleError A d) z‖ ≤ 2/d := by
  rw [(a.error_diff i).deriv]
  apply (norm_add_le _ _).trans
  exact (add_le_add (a.term_bound (band_neg i)) (a.term_bound i)).trans_eq (by ring)
end Herman
end
end ANNS.ChapterIII.Dynamics
