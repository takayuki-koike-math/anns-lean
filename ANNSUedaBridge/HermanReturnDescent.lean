module

public import ANNSUedaBridge.HermanReturnScale

/-! # ANNS III.3.11. Proof of descent with analytic inverse and the original real angle. -/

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

theorem Normalizes.descend (a : Normalizes V A) (p : 0 < θ)
    (c : RotationConjugate (a.next θ) (Int.fract θ⁻¹)) :
    RotationConjugate V θ := by
  obtain ⟨L,u,v,e⟩ := c
  let h := restoreIso A L p
  let w := a.restore_period p e
  refine ⟨circleUnit h w,?_,?_,fun x => a.restore_dynamics L p x⟩
  · intro x _
    change AnalyticAt ℝ (restoreIso A L p) x
    rw [show ⇑(restoreIso A L p) =
        fun y => A.symm ((L:CircleDeg1Lift) (y/θ)) from funext (restore_apply _ _ _)]
    exact (a.inv _).comp ((u _ (mem_univ _)).comp (f:=fun y : ℝ => y/θ)
      (analyticAt_id.div analyticAt_const p.ne'))
  · rw [show ⇑(↑(circleUnit h w)⁻¹ : CircleDeg1Lift) =
        fun y => (↑L⁻¹:CircleDeg1Lift) (A y) * θ from
        funext fun y => (circleUnit_inverse _ _ _).trans (restore_inverse A L p y)]
    intro x _
    exact ((v _ (mem_univ _)).comp (a.hol x)).mul analyticAt_const

theorem Normalizes.previous (a : Normalizes V A) (h : Irrational θ)
    (c : RotationConjugate (a.next (alpha θ n)) (alpha θ (n+1))) :
    RotationConjugate V (alpha θ n) := by
  rw [alpha_succ] at c
  exact a.descend (alpha_pos h _) c

end Herman
end
end ANNS.ChapterIII.Dynamics
