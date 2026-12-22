module

public import ANNSUedaBridge.HermanReturnAngle

/-! # ANNS III.3.11. Restore the old period in a coordinate for the new rotation. -/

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
open Renormalization CircleKAM CircleDeg1Lift
variable {θ x y t r C : ℝ} {n m k : ℕ} {V L W : CircleDeg1Liftˣ}
  {A : ℝ ≃o ℝ} {B : ℝ → ℝ}

theorem Normalizes.uncorrect (a : Normalizes V A)
    (c : ∀ x : ℝ, (a.next θ : CircleDeg1Lift) ((L:CircleDeg1Lift) x) =
      (L:CircleDeg1Lift) (x + Int.fract θ⁻¹)) (x : ℝ) :
    (L:CircleDeg1Lift) (x+θ⁻¹) = A (A.symm ((L:CircleDeg1Lift) x) + 1) := by
  have t := c x
  rw [a.next_apply,Int.fract,← add_sub_assoc,map_sub_int] at t
  exact (sub_left_inj.mp t).symm

def restoreIso (A : ℝ ≃o ℝ) (L : CircleDeg1Liftˣ) (p : 0 < θ) : ℝ ≃o ℝ :=
  ((OrderIso.divRight₀ θ p).trans (toOrderIso L)).trans A.symm

theorem restore_apply (A : ℝ ≃o ℝ) (L : CircleDeg1Liftˣ) (p : 0 < θ) (x : ℝ) :
    restoreIso A L p x = A.symm ((L:CircleDeg1Lift) (x/θ)) := rfl

theorem restore_inverse (A : ℝ ≃o ℝ) (L : CircleDeg1Liftˣ) (p : 0 < θ) (x : ℝ) :
    (restoreIso A L p).symm x = (↑L⁻¹:CircleDeg1Lift) (A x) * θ := by
  apply (restoreIso A L p).injective
  rw [OrderIso.apply_symm_apply,restore_apply,mul_div_cancel_right₀ _ p.ne',
    units_apply_inv_apply,A.symm_apply_apply]

theorem Normalizes.restore_period (a : Normalizes V A) (p : 0 < θ)
    (c : ∀ x : ℝ, (a.next θ : CircleDeg1Lift) ((L:CircleDeg1Lift) x) =
      (L:CircleDeg1Lift) (x + Int.fract θ⁻¹)) (x : ℝ) :
    restoreIso A L p (x+1) = restoreIso A L p x + 1 := by
  rw [restore_apply,add_div,one_div,a.uncorrect c,A.symm_apply_apply,restore_apply]

theorem Normalizes.restore_dynamics (a : Normalizes V A) (L : CircleDeg1Liftˣ)
    (p : 0 < θ) (x : ℝ) :
    (V:CircleDeg1Lift) (restoreIso A L p x) = restoreIso A L p (x+θ) := by
  rw [restore_apply,restore_apply,add_div,div_self p.ne',map_add_one,a.inverse]

end Herman
end
end ANNS.ChapterIII.Dynamics
