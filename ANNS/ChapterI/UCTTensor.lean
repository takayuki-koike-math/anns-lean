module

public import ANNS.ChapterI.ExactSequenceTorsion
public import ANNS.ChapterI.SingularCohomology
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-! # Tensoring a surjection with torsion kernel by a divisible group
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Function
open scoped TensorProduct
universe u v w

namespace ANNS.UniversalCoefficients

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]
  (G : Type*) [AddCommGroup G] [DivisibleBy G ℤ]

theorem torsion_tmul (x : A) (hx : x ∈ Submodule.torsion ℤ A) (y : G) :
    x ⊗ₜ[ℤ] y = 0 := by
  obtain ⟨n,hn⟩ := hx
  have h : (n : ℤ) ≠ 0 := nonZeroDivisors.ne_zero n.property
  change (n : ℤ) • x = 0 at hn
  conv_lhs => arg 3; rw [← DivisibleBy.div_cancel y h]
  rw [← TensorProduct.smul_tmul,hn,TensorProduct.zero_tmul]

theorem rTensor_bijective (p : A →ₗ[ℤ] B) (hp : Surjective p)
    (ht : p.ker ≤ Submodule.torsion ℤ A) : Bijective (p.rTensor G) := by
  refine ⟨LinearMap.ker_eq_bot.mp ?_,LinearMap.rTensor_surjective _ hp⟩
  have e := rTensor_exact G (LinearMap.exact_subtype_ker_map p) hp
  rw [Function.Exact.linearMap_ker_eq e]
  suffices h : p.ker.subtype.rTensor G = 0 by rw [h,LinearMap.range_zero]
  apply TensorProduct.ext
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  exact torsion_tmul G x.val (ht x.property) y

end ANNS.UniversalCoefficients
