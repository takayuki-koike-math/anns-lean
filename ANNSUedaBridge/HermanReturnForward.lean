module

public import ANNSUedaBridge.HermanReturnDescent

/-! # ANNS III.3.11. A conjugacy induces a normalized conjugacy in the new coordinate. -/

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

def inducedIso (A : ℝ ≃o ℝ) (L : CircleDeg1Liftˣ) (p : 0 < θ) : ℝ ≃o ℝ :=
  ((OrderIso.mulLeft₀ θ p).trans (toOrderIso L)).trans A

theorem induced_apply (A : ℝ ≃o ℝ) (L : CircleDeg1Liftˣ) (p : 0 < θ) (x : ℝ) :
    inducedIso A L p x = A ((L:CircleDeg1Lift) (θ*x)) := rfl

theorem induced_inverse (A : ℝ ≃o ℝ) (L : CircleDeg1Liftˣ) (p : 0 < θ) (x : ℝ) :
    (inducedIso A L p).symm x = (↑L⁻¹:CircleDeg1Lift) (A.symm x) / θ := by
  apply (inducedIso A L p).injective
  rw [OrderIso.apply_symm_apply,induced_apply,mul_div_cancel₀ _ p.ne',
    units_apply_inv_apply,A.apply_symm_apply]

theorem Normalizes.induced_period (a : Normalizes V A) (p : 0 < θ)
    (e : ∀ x : ℝ, (V:CircleDeg1Lift) ((L:CircleDeg1Lift) x) = (L:CircleDeg1Lift) (x+θ))
    (x : ℝ) :
    inducedIso A L p (x+1) = inducedIso A L p x + 1 := by
  rw [induced_apply,mul_add,mul_one,← e,a.move,induced_apply]

theorem Normalizes.advance (a : Normalizes V A) (p : 0 < θ)
    (c : RotationConjugate V θ) :
    RotationConjugate (a.next θ) (Int.fract θ⁻¹) := by
  obtain ⟨L,u,v,e⟩ := c
  let h := inducedIso A L p
  let w := a.induced_period p e
  let K := circleUnit h w
  have j (x : ℝ) : (K:CircleDeg1Lift) x = A ((L:CircleDeg1Lift) (θ*x)) := rfl
  refine ⟨K,?_,?_,?_⟩
  · rw [show ⇑(K:CircleDeg1Lift) = fun y => A ((L:CircleDeg1Lift) (θ*y)) from funext j]
    intro x _
    exact (a.hol _).comp ((u _ (mem_univ _)).comp (f:=fun y : ℝ => θ*y)
      (analyticAt_const.mul analyticAt_id))
  · rw [show ⇑(↑K⁻¹ : CircleDeg1Lift) = fun y => (↑L⁻¹:CircleDeg1Lift) (A.symm y) / θ from
        funext fun y => (circleUnit_inverse h w y).trans (induced_inverse A L p y)]
    intro x _
    exact ((v _ (mem_univ _)).comp (a.inv x)).div analyticAt_const p.ne'
  · intro x
    rw [Int.fract,← add_sub_assoc,map_sub_int,j,j,a.next_coord,mul_add,mul_inv_cancel₀ p.ne',
      map_add_one]

theorem Normalizes.iff_conjugate (a : Normalizes V A) (p : 0 < θ) :
    RotationConjugate (a.next θ) (Int.fract θ⁻¹) ↔ RotationConjugate V θ :=
  ⟨a.descend p,a.advance p⟩

end Herman
end
end ANNS.ChapterIII.Dynamics
