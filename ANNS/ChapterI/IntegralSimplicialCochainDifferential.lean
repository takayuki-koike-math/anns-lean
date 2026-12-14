module

public import ANNS.ChapterI.IntegralSimplicialCochainEvaluation
public import ANNS.ChapterI.IntegralNonnegativeCohomologyEquiv

/-! # The function coboundary is the dual of the actual integer boundary -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory
open scoped Simplicial BigOperators

namespace ANNS.Integral.SimplicialCochains

universe u v
variable (X : SSet.{u}) (F : Type v) [AddCommGroup F]

theorem chain_boundary_generator (n : ℕ) (s : X _⦋n+1⦌) :
    ((integerComplex X).d (n+1) n).hom ((X.ιChainComplex (R := ModuleCat.of ℤ (ULift.{u} ℤ)) s).hom (ULift.up 1))=
      ∑ i : Fin (n+2),(-1 : ℤ)^i.val • ((X.ιChainComplex (R := ModuleCat.of ℤ (ULift.{u} ℤ)) (X.δ i s)).hom (ULift.up 1)) := by
  have h := congrArg
    (fun f : ModuleCat.of ℤ (ULift.{u} ℤ) ⟶ (integerComplex X).X n ↦ f.hom (ULift.up 1))
    (SSet.ιChainComplex_d X (ModuleCat.of ℤ (ULift.{u} ℤ)) s)
  simp only [ModuleCat.hom_comp,ModuleCat.hom_sum,ModuleCat.hom_zsmul,
    LinearMap.comp_apply,LinearMap.sum_apply] at h
  calc
    _ = _ := h
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rfl

def integralDifferential (n : ℕ) :
    ((integerComplex X).X n →ₗ[ℤ] F) →ₗ[ℤ] ((integerComplex X).X (n+1) →ₗ[ℤ] F) where
  toFun f := f.comp ((integerComplex X).d (n+1) n).hom
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem functionEquiv_differential (n : ℕ) (f : (integerComplex X).X n →ₗ[ℤ] F) :
    functionEquiv X F (n+1) (integralDifferential X F n f)=
      differential X F n (functionEquiv X F n f) := by
  funext s
  rw [functionEquiv_apply,differential_apply]
  change f (((integerComplex X).d (n+1) n).hom ((X.ιChainComplex (R := ModuleCat.of ℤ (ULift.{u} ℤ)) s).hom (ULift.up 1)))=_
  rw [chain_boundary_generator,map_sum]
  simp only [map_zsmul,functionEquiv_apply]

theorem integralDifferential_square (n : ℕ) (f : (integerComplex X).X n →ₗ[ℤ] F) :
    integralDifferential X F (n+1) (integralDifferential X F n f)=0 := by
  apply (functionEquiv X F (n+2)).injective
  rw [functionEquiv_differential,functionEquiv_differential,differential_square,map_zero]

abbrev IntegralDualCohomology (n : ℕ) :=
  NonnegativeCohomology.Cohomology (integralDifferential X F) (integralDifferential_square X F) n

def functionCohomologyEquiv (n : ℕ) : IntegralDualCohomology X F n ≃ₗ[ℤ] Cohomology X F n :=
  NonnegativeCohomology.cohomologyEquiv (integralDifferential X F) (integralDifferential_square X F)
    (differential X F) (differential_square X F) (functionEquiv X F)
    (functionEquiv_differential X F) n

end ANNS.Integral.SimplicialCochains
