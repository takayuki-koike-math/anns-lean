module

public import ANNS.ChapterI.IntegralCoefficientMaps
public import ANNS.ChapterI.IntegralSimplicialOrdinaryCohomology

/-! # Function coefficients agree with literal postcomposition on integer-chain duals -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory
open scoped Simplicial

namespace ANNS.Integral.SimplicialCochains

universe u v w
variable (X : SSet.{u}) {F : Type v} {G : Type w} [AddCommGroup F] [AddCommGroup G]
    (f : F →ₗ[ℤ] G)

theorem functionEquiv_symm_coefficientMap (q : ℕ) (c : Cochain X F q) :
    (functionEquiv X G q).symm (coefficientMap X f q c)=f.comp ((functionEquiv X F q).symm c) := by
  apply functional_ext X G q
  intro s
  rw [functionEquiv_symm_generator,LinearMap.comp_apply,functionEquiv_symm_generator]
  rfl

def ordinaryCoefficientMap (q : ℕ) : ANNS.ChainCohomology.cohomology (integerComplex X) F q →ₗ[ℤ]
    ANNS.ChainCohomology.cohomology (integerComplex X) G q :=
  DualHomology.coefficientMap ((integerComplex X).sc q).f.hom ((integerComplex X).sc q).g.hom
    (ANNS.ChainCohomology.boundary_comp (integerComplex X) q) f

theorem ordinaryCohomologyEquiv_coefficient (q : ℕ) (x : Cohomology X F q) :
    ordinaryCohomologyEquiv X G q (coefficientCohomology X f q x)=
      ordinaryCoefficientMap X f q (ordinaryCohomologyEquiv X F q x) := by
  refine Quotient.inductionOn x ?_
  intro a
  apply congrArg Submodule.Quotient.mk
  apply Subtype.ext
  exact functionEquiv_symm_coefficientMap X f q a.val

theorem ordinaryCohomologyEquiv_symm_coefficient (q : ℕ)
    (x : ANNS.ChainCohomology.cohomology (integerComplex X) F q) :
    (ordinaryCohomologyEquiv X G q).symm (ordinaryCoefficientMap X f q x)=
      coefficientCohomology X f q ((ordinaryCohomologyEquiv X F q).symm x) := by
  apply (ordinaryCohomologyEquiv X G q).injective
  rw [LinearEquiv.apply_symm_apply,ordinaryCohomologyEquiv_coefficient,LinearEquiv.apply_symm_apply]

end ANNS.Integral.SimplicialCochains
