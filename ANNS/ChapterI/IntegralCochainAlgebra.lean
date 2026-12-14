module

public import ANNS.ChapterI.SingularZeroComponents
public import Mathlib.Algebra.Category.ModuleCat.Products

/-! # Integer-linear evaluation on actual free-chain generators

These equivalences apply to every abelian coefficient group.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
open CategoryTheory Limits
open scoped DirectSum Classical

namespace ANNS.Integral.CochainAlgebra

universe u
variable {A B F : Type*} [AddCommGroup A] [Module ℤ A] [AddCommGroup B] [Module ℤ B]
    [AddCommGroup F]

def homCongrLeft (e : A ≃ₗ[ℤ] B) : (A →ₗ[ℤ] F) ≃ₗ[ℤ] (B →ₗ[ℤ] F) where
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

def directSumIntHomEquiv (ι : Type u) (F : Type*) [AddCommGroup F] :
    ((⨁ _ : ι,ULift.{u} ℤ) →ₗ[ℤ] F) ≃ₗ[ℤ] (ι → F) where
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

end ANNS.Integral.CochainAlgebra
