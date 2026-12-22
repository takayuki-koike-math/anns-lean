module

public import ANNSUedaBridge.HermanAngleReal

/-! # ANNS III.3.11. Differentiate the logarithm with an explicit denominator. -/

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
def angularTerm (A d : ℝ) (z : ℂ) :=
  discWeight A d z / ((A:ℂ) * (1-discWeight A d z))

theorem periodExp_diff (A : ℝ) (z : ℂ) :
    HasDerivAt (periodExp A) (periodExp A z * (2*(Real.pi:ℂ)*I)/A) z := by
  rw [show periodExp A = fun w : ℂ => Complex.exp ((2*Real.pi*I)*(w/A)) from
    funext fun _ => turn_formula _]
  convert (((hasDerivAt_id' z).div_const (A:ℂ)).const_mul (2*(Real.pi:ℂ)*I)).cexp using 1
  ring

theorem weight_diff (A d : ℝ) (z : ℂ) :
    HasDerivAt (discWeight A d) (discWeight A d z * (2*(Real.pi:ℂ)*I)/A) z := by
  unfold discWeight
  convert (periodExp_diff A z).const_mul (markRadius A d:ℂ) using 1
  ring

theorem Spacious.correction_diff (a : Spacious A d r) (i : z ∈ band 4) :
    HasDerivAt (correctionAngle A d) (-angularTerm A d z) z := by
  have k := (((weight_diff A d z).const_sub 1).clog (a.weight_slit i)).div_const
    (2*(Real.pi:ℂ)*I)
  unfold correctionAngle angleLog angularTerm
  convert k using 1
  have v := a.weight_ne i
  have h := ofReal_ne_zero.mpr a.pos.ne'
  have t := angle_ne
  field_simp
end Herman
end
end ANNS.ChapterIII.Dynamics
