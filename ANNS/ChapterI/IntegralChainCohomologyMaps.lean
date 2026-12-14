module

public import ANNS.ChapterI.IntegralChainCohomologyComplexModel
public import ANNS.ChapterI.IntegralNonnegativeCohomologyMaps

/-! # Actual pullback of integer-chain duals with arbitrary abelian coefficients -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory

namespace ANNS.Integral.ChainCohomology
open ANNS.Integral.NonnegativeCohomology

universe u v
variable (F : Type v) [AddCommGroup F]
    {K L P : ChainComplex (ModuleCat.{u} ℤ) ℕ}

def dualChainMap (φ : K ⟶ L) (n : ℕ) : (L.X n →ₗ[ℤ] F) →ₗ[ℤ] (K.X n →ₗ[ℤ] F) where
  toFun c := c.comp (φ.f n).hom
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem dualChainMap_d (φ : K ⟶ L) (n : ℕ) (c : L.X n →ₗ[ℤ] F) :
    dualChainMap F φ (n+1) (complexDifferential L F n c)=
      complexDifferential K F n (dualChainMap F φ n c) := by
  ext x
  exact congrArg c (congrArg (fun k : K.X (n+1) ⟶ L.X n ↦ k.hom x) (φ.comm (n+1) n))

def dualCohomologyMap (φ : K ⟶ L) (n : ℕ) : ComplexCohomology L F n →ₗ[ℤ] ComplexCohomology K F n :=
  cohomologyMap (complexDifferential L F) (complexDifferential_square L F)
    (complexDifferential K F) (complexDifferential_square K F)
    (dualChainMap F φ) (dualChainMap_d F φ) n

theorem dualCohomologyMap_id (n : ℕ) (x : ComplexCohomology K F n) :
    dualCohomologyMap F (𝟙 K) n x=x := by
  refine Quotient.inductionOn x (fun _ ↦ rfl)

theorem dualCohomologyMap_comp (φ : K ⟶ L) (ψ : L ⟶ P) (n : ℕ) (x : ComplexCohomology P F n) :
    dualCohomologyMap F (φ ≫ ψ) n x=dualCohomologyMap F φ n (dualCohomologyMap F ψ n x) := by
  refine Quotient.inductionOn x (fun _ ↦ rfl)

end ANNS.Integral.ChainCohomology
