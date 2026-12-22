module

public import ANNSUedaBridge.HermanStability

/-! # ANNS III.3.11. Reflection of a real lift and reversal of time. -/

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
open Brjuno Renormalization CircleKAM
variable {θ C L x y r s t u v A B D : ℝ} {n m i j k : ℕ} {w : ℕ → ℝ}
  {V W : CircleDeg1Liftˣ} {F G : ℂ → ℂ}
open CircleDeg1Lift

def reflectLift (U : CircleDeg1Lift) : CircleDeg1Lift where
  toFun x := -U (-x)
  monotone' _ _ h := neg_le_neg (U.monotone (neg_le_neg h))
  map_add_one' x := by
    have h := U.map_add_one (-(x+1))
    rw [show -(x+1)+1 = -x by ring] at h
    linarith

theorem reflection_apply (U : CircleDeg1Lift) (x : ℝ) : reflectLift U x = -U (-x) := rfl

def reflected (V : CircleDeg1Liftˣ) : CircleDeg1Liftˣ :=
  ⟨reflectLift V,reflectLift (↑V⁻¹:CircleDeg1Lift),by
    ext x
    rw [CircleDeg1Lift.mul_apply,reflection_apply,reflection_apply,neg_neg,units_apply_inv_apply,neg_neg]
    rfl,by
    ext x
    rw [CircleDeg1Lift.mul_apply,reflection_apply,reflection_apply,neg_neg,units_inv_apply_apply,neg_neg]
    rfl⟩

theorem reflected_apply (V : CircleDeg1Liftˣ) (x : ℝ) :
    (reflected V : CircleDeg1Lift) x = -(V:CircleDeg1Lift) (-x) := rfl

theorem reflected_inv (V : CircleDeg1Liftˣ) : (reflected V)⁻¹ = reflected V⁻¹ := rfl

def reverseTime (V : CircleDeg1Liftˣ) : CircleDeg1Liftˣ := reflected V⁻¹

theorem reverse_apply (V : CircleDeg1Liftˣ) (x : ℝ) :
    (reverseTime V : CircleDeg1Lift) x = -(↑V⁻¹:CircleDeg1Lift) (-x) := rfl

theorem reverse_twice (V : CircleDeg1Liftˣ) : reverseTime (reverseTime V) = V := by
  apply Units.ext
  ext x
  rw [reverse_apply,reverseTime,reflected_inv,inv_inv,reflected_apply,neg_neg,neg_neg]

end Herman
end
end ANNS.ChapterIII.Dynamics
