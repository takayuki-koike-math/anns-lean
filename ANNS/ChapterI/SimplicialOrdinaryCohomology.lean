module

public import ANNS.ChapterI.SimplicialCochainDifferential
public import ANNS.ChapterI.ChainCohomologyComplexModel
public import ANNS.ChapterI.SingularCohomologyScalars

/-! # Function cochains and ordinary singular cohomology agree

This is a chain-level identification descended to the actual quotients.
It applies to all spaces and all degrees; it does not use a good-cover
comparison, subdivision, or any additional topological assumption.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory
open scoped Simplicial ANNS.DualHomology

namespace ANNS.SimplicialCochains

universe u v
variable (X : SSet.{u}) (F : Type v) [AddCommGroup F] [Module ℂ F]

def ordinaryCohomologyEquiv (n : ℕ) : Cohomology X F n ≃ₗ[ℂ]
    ChainCohomology.cohomology (integerComplex X) F n :=
  (functionCohomologyEquiv X F n).symm.trans
    (ChainCohomology.complexCohomologyEquiv (integerComplex X) F n)

end ANNS.SimplicialCochains

namespace ANNS.AlgebraicTopology

universe u v
variable (X : Type u) [TopologicalSpace X] (F : Type v) [AddCommGroup F] [Module ℂ F]

def singularFunctionCohomologyEquiv (n : ℕ) :
    SimplicialCochains.Cohomology (TopCat.toSSet.obj (TopCat.of X)) F n ≃ₗ[ℂ]
      SingularCohomology X F n :=
  SimplicialCochains.ordinaryCohomologyEquiv (TopCat.toSSet.obj (TopCat.of X)) F n

def singularFunctionCohomologyZeroEquiv [PathConnectedSpace X] :
    SimplicialCochains.Cohomology (TopCat.toSSet.obj (TopCat.of X)) F 0 ≃ₗ[ℂ] F :=
  (singularFunctionCohomologyEquiv X F 0).trans (singularCohomologyZeroComplexEquiv X F)

theorem singularFunctionCohomology_positive [ContractibleSpace X] (n : ℕ) (hn : n≠0) :
    Subsingleton (SimplicialCochains.Cohomology (TopCat.toSSet.obj (TopCat.of X)) F n) := by
  let : Subsingleton (IntegralSingularHomology X n) := ModuleCat.isZero_iff_subsingleton.mp
    (integralSingularHomology_isZero_of_contractible X n hn)
  exact ((singularFunctionCohomologyEquiv X F n).trans
    (singularCohomologyComplexEquiv X F n)).injective.subsingleton

end ANNS.AlgebraicTopology
