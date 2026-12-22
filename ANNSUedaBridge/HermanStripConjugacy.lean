module

public import ANNSUedaBridge.HermanStripLift
public import ANNSUedaBridge.WideOptimality

/-! # ANNS III.3.11. The quantitative linearization threshold as a necessary bound for an obstruction. -/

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
namespace CircleKAM
open Brjuno
variable {θ A B C M R r s d q k x y : ℝ} {n j i m : ℕ}
open Complex Renormalization MeasureTheory
open scoped ComplexConjugate
variable {z w : ℂ} {F G H U : ℂ → ℂ} {l p : ℤ}
variable {f H₀ X : CircleDeg1Lift}
variable {V : CircleDeg1Liftˣ} {W : ℝ}

variable {t ν ε : ℝ}
variable {K : ℕ → ℂ → ℂ}

theorem Wide.rotation_conjugate (u : Wide V F θ r) (h : Irrational θ) (b : IsBrjuno θ)
    (p : sufficientWidth θ ≤ r) : RotationConjugate V θ := by
  obtain ⟨_,L,_,_,_,_,w⟩ := u.phi_lift h b p
  exact ⟨L,w⟩

theorem Wide.width_lt (u : Wide V F θ r) (h : Irrational θ) (b : IsBrjuno θ)
    (a : ¬ RotationConjugate V θ) : r < sufficientWidth θ :=
  lt_of_not_ge (fun p => a (u.rotation_conjugate h b p))

theorem Wide.width_by_phi (u : Wide V F θ r) (h : Irrational θ) (b : IsBrjuno θ)
    (a : ¬ RotationConjugate V θ) : r < 664000 * (1 + Herman.phi θ) :=
  (u.width_lt h b a).trans_le (threshold_linear h)

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
