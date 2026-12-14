module

public import ANNS.ChapterI.IntegralSimplicialCochainDifferential
public import ANNS.ChapterI.IntegralChainCohomologyComplexModel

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

namespace ANNS.Integral.SimplicialCochains

universe u v
variable (X : SSet.{u}) (F : Type v) [AddCommGroup F]

def ordinaryCohomologyEquiv (n : ℕ) : Cohomology X F n ≃ₗ[ℤ]
    ANNS.ChainCohomology.cohomology (integerComplex X) F n :=
  (functionCohomologyEquiv X F n).symm.trans
    (ChainCohomology.complexCohomologyEquiv (integerComplex X) F n)

end ANNS.Integral.SimplicialCochains

