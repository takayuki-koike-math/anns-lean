module

public import ANNSUedaBridge.HermanCrossingCriterion
public import ANNSUedaBridge.CylinderStraightening

/-! # ANNS III.3.11. Reflection of a real-linear differential. -/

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
def imageConj (H : ℂ → ℂ) (z : ℂ) := conj (H (conj z))

def balance (H : ℂ → ℂ) (z : ℂ) := (1/2:ℂ) * (H z + imageConj H z)

theorem balance_real (H : ℂ → ℂ) (z : ℂ) :
    balance H (conj z) = conj (balance H z) := by
  simp [balance,imageConj,add_comm,map_ofNat]

theorem balance_period (h : Periodic H (A:ℂ)) : Periodic (balance H) (A:ℂ) := by
  intro z
  simp only [balance,imageConj,map_add,conj_ofReal,h z,h (conj z)]

theorem balance_bound (h : ∀ z : ℂ, ‖H z‖ ≤ M) (z : ℂ) : ‖balance H z‖ ≤ M := by
  rw [balance,imageConj,norm_mul,norm_div,norm_one,norm_ofNat]
  have t := norm_add_le (H z) (conj (H (conj z)))
  rw [norm_conj] at t
  linarith only [t,h z,h (conj z)]

theorem imageConj_diff (h : HasFDerivAt H (jac a b) (conj z)) :
    HasFDerivAt (imageConj H) (jac (conj a) (conj b)) z := by
  have u (w : ℂ) : HasFDerivAt (conj : ℂ → ℂ) (conjCLE : ℂ →L[ℝ] ℂ) w :=
    (conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt
  refine ((u _).comp z (h.comp z (u z))).congr_fderiv ?_
  ext1 w
  change conj (jac a b (conj w)) = jac _ _ w
  simp [jac_apply]
end Herman
end
end ANNS.ChapterIII.Dynamics
