module

public import ANNSUedaBridge.HermanMirrorChart

/-! # ANNS III.3.11. The linear differential relation survives averaging. -/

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
open Renormalization Complex
open scoped ComplexConjugate NNReal
variable {A M N r u v : ℝ} {z w a b c d : ℂ} {F G H J U V : ℂ → ℂ} {P : ℂ ≃ₜ ℂ}
/-- Only the prescribed derivatives at this point and its reflection
are used here. The coefficients may have any allowed extension away
from the patch on which holomorphicity is needed. -/
structure MirrorRatio (F G : ℂ → ℂ) (z a b : ℂ) : Prop where
  direct : a * F z = b * (1 + G z)
  other : conj a * F (conj z) = conj b * (1 + G (conj z))

theorem ratio_solution (e : ∀ w, (1+G w)*U w = F w*(1+V w))
    (d : ∀ w, 1 + G w ≠ 0) (h : a * F z = b * (1 + G z)) :
    a * U z = b * (1 + V z) := by
  apply mul_right_cancel₀ (d z)
  linear_combination a * (e z) + (1+V z) * h

theorem MirrorRatio.solution (h : MirrorRatio F G z a b)
    (e : ∀ w, (1+G w)*U w = F w*(1+V w)) (d : ∀ w, 1 + G w ≠ 0) :
    a * balance U z = b * (1 + balance V z) := by
  have l := ratio_solution e d h.direct
  have t := congrArg (conj : ℂ → ℂ) (ratio_solution e d h.other)
  simp only [map_mul,starRingEnd_self_apply,map_add,map_one] at t
  unfold balance imageConj
  linear_combination (1/2:ℂ)*l + (1/2:ℂ)*t

theorem balance_nonzero (u : Response A M F G H) (m : M ≤ 1/8) (z) :
    ‖balance F z‖ < ‖1 + balance G z‖ := by
  have a := norm_sub_le (1 + balance G z) (balance G z)
  rw [add_sub_cancel_right,norm_one] at a
  linarith only [a,m,balance_bound u.in_bound z,balance_bound u.out_bound z]
end Herman
end
end ANNS.ChapterIII.Dynamics
