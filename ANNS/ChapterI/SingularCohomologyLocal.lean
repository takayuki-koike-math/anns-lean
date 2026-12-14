module

public import ANNS.ChapterI.SingularCohomology

/-! # Ordinary continuous singular cohomology on contractible chart domains

These are the actual integral singular chains and their dual quotient.
The degree-zero identification uses mathlib's homology augmentation, and
positive vanishing uses its homotopy invariance together with the proved
divisible-coefficient evaluation isomorphism. No excision or subdivision
claim is assumed here.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory

namespace ANNS.AlgebraicTopology

universe u
variable (X : Type u) [TopologicalSpace X] (F : Type*) [AddCommGroup F] [DivisibleBy F ℤ]

def singularCohomologyZeroEquiv [PathConnectedSpace X] : SingularCohomology X F 0 ≃ₗ[ℤ] F := by
  let eH : IntegralSingularHomology X 0 ≃ₗ[ℤ] ℤ :=
    (integralSingularHomologyZeroIso X).toLinearEquiv.trans ULift.moduleEquiv
  exact (singularCohomologyDivisibleEquiv X F 0).trans
    ((LinearEquiv.arrowCongr eH (LinearEquiv.refl ℤ F)).trans (LinearMap.ringLmapEquivSelf ℤ ℤ F))

theorem singularCohomology_positive_of_contractible [ContractibleSpace X] (n : ℕ) (hn : n ≠ 0) :
    Subsingleton (SingularCohomology X F n) := by
  let : Subsingleton (IntegralSingularHomology X n) := ModuleCat.isZero_iff_subsingleton.mp
    (integralSingularHomology_isZero_of_contractible X n hn)
  have e := singularCohomologyDivisibleEquiv X F n
  exact e.injective.subsingleton

end ANNS.AlgebraicTopology
