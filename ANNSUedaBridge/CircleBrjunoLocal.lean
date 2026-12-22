module

public import ANNSUedaBridge.CircleBrjunoTrace

/-! # ANNS III.3.11. Local analytic linearization under the Brjuno condition. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
open CircleKAM
variable {θ ν : ℝ}

/-- ANNS v1.2, III.3.11, the local Brjuno result mentioned after (255).
The radius of the neighbourhood depends only on the angle and strip width.
The conjugating homeomorphism and its inverse extend holomorphically, and
the conjugacy has an injective holomorphic lift on the half-strip. -/
theorem remark_3_11_local (h : Irrational θ) (b : IsBrjuno θ) (hr : 0 < ν) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (V : CircleDeg1Liftˣ) (F : ℂ → ℂ) (g : Circle → Circle),
      (V:CircleDeg1Lift).translationNumber = θ →
      DifferentiableOn ℂ F (strip ν) → (∀ x : ℝ, F x = ((V:CircleDeg1Lift) x:ℂ)) →
      (∀ z ∈ strip ν, ‖F z - (z+θ)‖ < ε) →
      (∀ x : ℝ, g (point x) = point ((V:CircleDeg1Lift) x)) →
      ∃ (k : Circle ≃ₜ Circle) (H : ℂ → ℂ),
        Welding.HolomorphicTrace k ∧ Welding.HolomorphicTrace k.symm ∧
        (∀ z, g (k z) = k (Circle.exp (2*Real.pi*θ) * z)) ∧
        Chart H (ν/2) (ν/64) (1/2) ∧ InjOn H (band (ν/2)) ∧
        (∀ x : ℝ, (k (point x):ℂ) = turn (H x)) ∧
        ∀ z ∈ band (ν/2), F (H z) = H (z+θ) := by
  obtain ⟨ε,p,u⟩ := lifted h b hr
  refine ⟨ε,p,?_⟩
  intro V F g r a l w e
  obtain ⟨H,L,c,v,m,t,_,_,s⟩ := u V F r a l w
  obtain ⟨k,q⟩ := c.homeo
  obtain ⟨j,d⟩ := c.traces q
  refine ⟨k,H,j,d,?_,c,v,?_,m⟩
  · intro z
    obtain ⟨x,rfl⟩ := all_points z
    have p : Circle.exp (2*Real.pi*θ) * point x = point (x+θ) := by
      rw [point,point,mul_add,Circle.exp_add,mul_comm]
    rw [p,c.real_action q t,c.real_action q t,e,s]
  · intro x
    rw [← q,show (point x:ℂ) = turn x from (circle x).symm,c.descend_turn]

end
end ANNS.ChapterIII.Dynamics
