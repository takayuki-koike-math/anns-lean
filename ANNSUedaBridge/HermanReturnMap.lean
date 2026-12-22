module

public import ANNSUedaBridge.HermanNormalizer

/-! # ANNS III.3.11. The old period in the new coordinate, corrected by the continued-fraction digit. -/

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

def shiftIso (A : ℝ ≃o ℝ) (θ : ℝ) : ℝ ≃o ℝ :=
  ((A.symm.trans (OrderIso.addRight 1)).trans A).trans
    (OrderIso.addRight (- (⌊θ⁻¹⌋:ℝ)))

theorem shift_apply (A : ℝ ≃o ℝ) (θ x : ℝ) :
    shiftIso A θ x = A (A.symm x + 1) - ⌊θ⁻¹⌋ := rfl

theorem Normalizes.period (a : Normalizes V A) (θ x : ℝ) :
    shiftIso A θ (x+1) = shiftIso A θ x + 1 := by
  rw [shift_apply,shift_apply,a.inverse,← map_add_one,a.move]
  ring

def Normalizes.next (a : Normalizes V A) (θ : ℝ) : CircleDeg1Liftˣ :=
  circleUnit _ (a.period θ)

theorem Normalizes.next_apply (a : Normalizes V A) (θ x : ℝ) :
    (a.next θ : CircleDeg1Lift) x = A (A.symm x + 1) - ⌊θ⁻¹⌋ := rfl

theorem Normalizes.next_coord (a : Normalizes V A) (θ x : ℝ) :
    (a.next θ : CircleDeg1Lift) (A x) = A (x+1) - ⌊θ⁻¹⌋ := by
  rw [a.next_apply,A.symm_apply_apply]

theorem Normalizes.next_hol (a : Normalizes V A) (θ : ℝ) :
    AnalyticOnNhd ℝ (a.next θ : CircleDeg1Lift) univ := by
  intro x _
  exact ((a.hol _).comp (f:=fun t => A.symm t + 1)
    ((a.inv x).add analyticAt_const)).sub analyticAt_const

theorem Normalizes.next_inv (a : Normalizes V A) (θ : ℝ) :
    AnalyticOnNhd ℝ (↑(a.next θ)⁻¹ : CircleDeg1Lift) univ := by
  have e : ⇑(↑(a.next θ)⁻¹ : CircleDeg1Lift) =
      fun x => A (A.symm (x + (⌊θ⁻¹⌋:ℝ)) - 1) := by
    funext x
    apply (toOrderIso (a.next θ)).injective
    change (a.next θ : CircleDeg1Lift) _ = (a.next θ : CircleDeg1Lift) _
    rw [units_apply_inv_apply,a.next_coord,sub_add_cancel,A.apply_symm_apply,add_sub_cancel_right]
  rw [e]
  intro x _
  have t := (a.inv _).comp (f:=fun y : ℝ => y + (⌊θ⁻¹⌋:ℝ)) (analyticAt_id.add analyticAt_const (x:=x))
  exact (a.hol _).comp (t.sub analyticAt_const)

end Herman
end
end ANNS.ChapterIII.Dynamics
