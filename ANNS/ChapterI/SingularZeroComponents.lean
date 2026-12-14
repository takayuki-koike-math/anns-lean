module

public import ANNS.ChapterI.SingularCohomologyScalars
public import Mathlib.Algebra.Category.ModuleCat.Products

/-! # Ordinary singular H^0 as functions on the actual path components

This uses mathlib's singular H_0 coproduct isomorphism and the proved
divisible-coefficient evaluation isomorphism. The comparison is complex
linear and includes empty and disconnected spaces.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
open CategoryTheory Limits
open scoped DirectSum Classical

namespace ANNS.AlgebraicTopology

universe u
variable {A B F : Type*} [AddCommGroup A] [Module ℤ A] [AddCommGroup B] [Module ℤ B]
    [AddCommGroup F] [Module ℂ F]

def complexHomCongrLeft (e : A ≃ₗ[ℤ] B) : (A →ₗ[ℤ] F) ≃ₗ[ℂ] (B →ₗ[ℤ] F) where
  toFun f := f.comp e.symm.toLinearMap
  invFun f := f.comp e.toLinearMap
  left_inv f := by ext x; exact congrArg f (e.symm_apply_apply x)
  right_inv f := by ext x; exact congrArg f (e.apply_symm_apply x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def uliftIntFunctional (z : F) : ULift.{u} ℤ →ₗ[ℤ] F where
  toFun a := a.down • z
  map_add' a b := add_smul a.down b.down z
  map_smul' k a := mul_smul k a.down z

def directSumIntHomEquiv (ι : Type u) (F : Type*) [AddCommGroup F] [Module ℂ F] :
    ((⨁ _ : ι,ULift.{u} ℤ) →ₗ[ℤ] F) ≃ₗ[ℂ] (ι → F) where
  toFun f i := f (DirectSum.lof ℤ ι (fun _ ↦ ULift.{u} ℤ) i (ULift.up 1))
  invFun v := DirectSum.toModule ℤ ι F (fun i ↦ uliftIntFunctional (v i))
  left_inv f := by
    apply DirectSum.linearMap_ext
    intro i
    apply LinearMap.ext
    intro a
    rw [LinearMap.comp_apply,DirectSum.toModule_lof,LinearMap.comp_apply]
    have ha : a=a.down • (ULift.up (1 : ℤ) : ULift.{u} ℤ) := by
      apply ULift.ext
      simp
    change a.down • f (DirectSum.lof ℤ ι (fun _ ↦ ULift.{u} ℤ) i (ULift.up 1))=_
    conv_rhs => rw [ha,map_smul,map_smul]
  right_inv v := by
    funext i
    change DirectSum.toModule ℤ ι F (fun i ↦ uliftIntFunctional (v i))
      (DirectSum.lof ℤ ι (fun _ ↦ ULift.{u} ℤ) i (ULift.up 1))=v i
    rw [DirectSum.toModule_lof]
    exact one_smul ℤ (v i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (X : Type u) [TopologicalSpace X]

def singularHomologyZeroDirectSum : IntegralSingularHomology X 0 ≃ₗ[ℤ]
    ⨁ _ : ZerothHomotopy X,ULift.{u} ℤ :=
  ((TopCat.of X).singularHomology₀Iso (ModuleCat.of ℤ (ULift.{u} ℤ))).toLinearEquiv.trans
    (ModuleCat.coprodIsoDirectSum (fun _ : ZerothHomotopy X ↦ ModuleCat.of ℤ (ULift.{u} ℤ))).toLinearEquiv

def singularZeroComponentsEquiv (F : Type*) [AddCommGroup F] [Module ℂ F] :
    SingularCohomology X F 0 ≃ₗ[ℂ] (ZerothHomotopy X → F) :=
  (singularCohomologyComplexEquiv X F 0).trans
    ((complexHomCongrLeft (singularHomologyZeroDirectSum X)).trans
      (directSumIntHomEquiv (ZerothHomotopy X) F))

end ANNS.AlgebraicTopology
