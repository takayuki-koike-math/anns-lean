module

public import ANNSUedaBridge.HermanReturnFormula

/-! # ANNS III.3.11. The real coordinate on the first fundamental interval for a conjugate of a rotation. -/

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

def rigid (θ : ℝ) := translate (Multiplicative.ofAdd θ)

theorem rigid_apply (θ x : ℝ) : (rigid θ:CircleDeg1Lift) x = θ + x := rfl

theorem rigid_rotation (θ : ℝ) : RotationConjugate (rigid θ) θ := by
  refine ⟨1,fun _ _ => analyticAt_id,fun _ _ => ?_,fun x => ?_⟩
  · rw [inv_one]
    exact analyticAt_id
  · exact add_comm θ x

theorem conjugate_step (p : 0 < θ) (a : RotationConjugate V θ) :
    ReturnStep V (rigid (Int.fract θ⁻¹)) θ := by
  obtain ⟨L,u,v,e⟩ := a
  let A := (toOrderIso L).symm.trans (OrderIso.divRight₀ θ p)
  have j (x : ℝ) : A x = (↑L⁻¹:CircleDeg1Lift) x / θ := rfl
  have k (x : ℝ) : A.symm x = (L:CircleDeg1Lift) (x*θ) := by
    apply A.injective
    rw [A.apply_symm_apply,j,units_inv_apply_apply,mul_div_cancel_right₀ _ p.ne']
  refine return_step_of_relations (A:=A) ?_ ?_ ?_ ?_
  · rw [show ⇑A = _ from funext j]
    exact fun x => (v _ (mem_univ _)).div analyticAt_const p.ne'
  · rw [show ⇑A.symm = _ from funext k]
    exact fun x => (u _ (mem_univ _)).comp (f:=fun y : ℝ => y*θ)
      (analyticAt_id.mul analyticAt_const)
  · intro x
    obtain ⟨y,rfl⟩ := (toOrderIso L).surjective x
    rw [coe_toOrderIso,e,j,j,units_inv_apply_apply,units_inv_apply_apply,
      add_div,div_self p.ne']
  · intro x
    rw [rigid_apply,j,j,map_add_one,add_div,one_div,Int.fract]
    ring

theorem rigid_step (p : 0 < θ) :
    ReturnStep (rigid θ) (rigid (Int.fract θ⁻¹)) θ :=
  conjugate_step p (rigid_rotation θ)

end Herman
end
end ANNS.ChapterIII.Dynamics
