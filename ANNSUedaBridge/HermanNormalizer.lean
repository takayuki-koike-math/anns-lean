module

public import ANNSUedaBridge.HermanTailCriterion
public import ANNS.ChapterIII.CircleDenjoy

/-! # ANNS III.3.11. A real analytic coordinate making the input lift a unit translation. -/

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

/-- Real part of the change of fundamental domain. The action of
integer translation in this coordinate will give the new lift. -/
structure Normalizes (V : CircleDeg1Liftˣ) (A : ℝ ≃o ℝ) : Prop where
  hol : ∀ x, AnalyticAt ℝ A x
  inv : ∀ x, AnalyticAt ℝ A.symm x
  move : ∀ x, A ((V:CircleDeg1Lift) x) = A x + 1

theorem Normalizes.inverse (a : Normalizes V A) (x : ℝ) :
    A.symm (x+1) = (V:CircleDeg1Lift) (A.symm x) := by
  apply A.injective
  rw [a.move,A.apply_symm_apply,A.apply_symm_apply]

def degreeOne (A : ℝ ≃o ℝ) (p : ∀ x : ℝ, A (x+1) = A x + 1) : CircleDeg1Lift :=
  ⟨⟨A,A.monotone⟩,p⟩

def circleUnit (A : ℝ ≃o ℝ) (p : ∀ x : ℝ, A (x+1) = A x + 1) : CircleDeg1Liftˣ :=
  (isUnit_iff_bijective.mpr (show Bijective (degreeOne A p) from A.bijective)).unit

theorem circleUnit_apply (A : ℝ ≃o ℝ) (p : ∀ x : ℝ, A (x+1) = A x + 1) (x : ℝ) :
    (circleUnit A p : CircleDeg1Lift) x = A x := rfl

theorem circleUnit_inverse (A : ℝ ≃o ℝ) (p : ∀ x : ℝ, A (x+1) = A x + 1) (x : ℝ) :
    (↑(circleUnit A p)⁻¹ : CircleDeg1Lift) x = A.symm x := by
  apply A.injective
  rw [A.apply_symm_apply]
  exact units_apply_inv_apply (circleUnit A p) x

end Herman
end
end ANNS.ChapterIII.Dynamics
