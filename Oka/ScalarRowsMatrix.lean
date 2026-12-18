module

public import Oka.ChangeScalarsExtension
public import Mathlib.LinearAlgebra.TensorProduct.Pi

/-! Extension of finite lists of generators and of their matrices of relations. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ScalarRows
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open TensorProduct ChangeScalars
variable {R S : Type} [CommRing R] [CommRing S] {φ : R →+* S}
variable {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
variable (v : M →ₛₗ[φ] N)
variable {I J : Type} [Fintype I] [Fintype J]
variable (w : I → M) (r : J → I → R)
open scoped TensorProduct

theorem combine :
    let _ := φ.toAlgebra
    ∀ z : S ⊗[R] (I → R),
      extend v ((Fintype.linearCombination R w).lTensor S z) =
        Fintype.linearCombination S (v ∘ w) (piScalarRight R S S I z) := by
  let _ := φ.toAlgebra
  intro _ z
  induction z using TensorProduct.inductionOn with
  | add z t hz ht => rw [map_add,map_add,map_add,map_add,hz,ht]
  | tmul a x =>
    rw [LinearMap.lTensor_tmul,on_tmul,piScalarRight_apply,piScalarRightHom_tmul]
    simp only [Fintype.linearCombination_apply,map_sum,Finset.smul_sum,Function.comp_apply,
      v.map_smulₛₗ,smul_smul]
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (fun b : S => b • v (w i)) (mul_comm a (φ (x i)))

theorem matrix (φ : R →+* S) :
    let _ := φ.toAlgebra
    ∀ z : S ⊗[R] (J → R),
      piScalarRight R S S I ((Fintype.linearCombination R r).lTensor S z) =
        Fintype.linearCombination S (fun j i => φ (r j i)) (piScalarRight R S S J z) := by
  let _ := φ.toAlgebra
  intro _ z
  induction z using TensorProduct.inductionOn with
  | add z t hz ht => rw [map_add,map_add,map_add,map_add,hz,ht]
  | tmul a x =>
    rw [LinearMap.lTensor_tmul,piScalarRight_apply,piScalarRightHom_tmul,
      piScalarRight_apply,piScalarRightHom_tmul]
    funext i
    simp only [Fintype.linearCombination_apply,Finset.sum_apply,Pi.smul_apply,
      smul_eq_mul,Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    change φ (x j * r j i) * a = (φ (x j) * a) * φ (r j i)
    rw [map_mul,mul_assoc,mul_assoc,mul_comm (φ (r j i))]
end Oka.Grauert.ScalarRows
