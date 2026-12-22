module

public import ANNSUedaBridge.HermanScaleAnnulus

/-! # ANNS III.3.11. Mutually inverse real disc automorphisms and their two exceptional values. -/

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
def discShift (a v : ℂ) := (v-a)/(1-a*v)
def discBack (a w : ℂ) := (w+a)/(1+a*w)
def offMarks (a w : ℂ) := w+a ≠ 0 ∧ 1+a*w ≠ 0

theorem discBack_identity (u : 1+a*w ≠ 0) (h : w ≠ 0) :
    (discBack a w-a)*(w⁻¹+a) = 1-a^2 := by
  rw [discBack,show w⁻¹+a = (1+a*w)/w by rw [add_div,one_div,mul_div_cancel_right₀ _ h],
    ← mul_div_assoc,sub_mul,div_mul_cancel₀ _ u,div_eq_iff h]
  ring

theorem discBack_reverse (u : offMarks a w) :
    ((discBack a w)⁻¹-a)*(w+a) = 1-a^2 := by
  rw [discBack,inv_div,sub_mul,div_mul_cancel₀ _ u.1]
  ring

theorem discBack_ne (u : offMarks a w) : discBack a w ≠ 0 := div_ne_zero u.1 u.2

theorem discBack_reg (u : offMarks a w) : AnalyticAt ℂ (discBack a) w :=
  (analyticAt_id.add analyticAt_const).div
    (analyticAt_const.add (analyticAt_const.mul analyticAt_id)) u.2
end Herman
end
end ANNS.ChapterIII.Dynamics
