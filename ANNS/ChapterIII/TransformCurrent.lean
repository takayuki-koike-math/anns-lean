module

public import ANNS.ChapterIII.CurrentJacobian

/-! # ANNS III.1, p.373. Constructing the transformed distribution coefficients -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 930000

set_option synthInstance.maxHeartbeats 160000

namespace ANNS.ChapterIII.Bidegree

open Complex
open scoped ComplexConjugate Classical

open ComplexTangent TopologicalSpace Filter Set
open scoped ContDiff Topology
open scoped TensorProduct

variable {n p q : ℕ}

open TensorProduct OneOne

open Jacobian Wirtinger Levi

variable {U V : Opens (H n)} {x : H n} {F G : H n → H n}

open MeasureTheory Positivity

open Transport

namespace Transport

def transform (h : Biholomorphic F G U V) (T : Current V) (v : Alg n) : Field (Current U) n :=
  ∑ i : Idx n,
    (T.comp (weightMap h v ((exteriorBasis n).coord i))) ⊗ₜ[ℂ] (exteriorBasis n) i

theorem weightMap_repr (h : Biholomorphic F G U V) (v : Alg n) (d : Alg n →ₗ[ℂ] ℂ)
    (φ : Test U) :
    (∑ i : Idx n, d ((exteriorBasis n) i) •
      weightMap h v ((exteriorBasis n).coord i) φ) = weightMap h v d φ := by
  apply test_ext
  intro y hy
  have he (w : Alg n) : (∑ i : Idx n,
      ((exteriorBasis n).coord i w) * d ((exteriorBasis n) i)) = d w := by
    conv_rhs => rw [← (exteriorBasis n).sum_repr w]
    simp only [map_sum,map_smul,smul_eq_mul,Module.Basis.coord_apply]
  change (testTable V).eval ⟨y,hy⟩ _ = weightMap h v d φ y
  rw [map_sum,weightMap_apply _ _ _ φ hy,← he]
  simp only [Finset.mul_sum,Finset.sum_mul,map_smul,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  change d ((exteriorBasis n) i) * weightMap h v ((exteriorBasis n).coord i) φ y = _
  rw [weightMap_apply _ _ _ φ hy]
  ring

theorem tested_transform (h : Biholomorphic F G U V) (T : Current V) (v : Alg n)
    (φ : Test U) (d : Alg n →ₗ[ℂ] ℂ) :
    d (tested U (transform h T v) φ) = T (weightMap h v d φ) := by
  rw [← weightMap_repr h v d φ]
  simp only [transform,map_sum,Finset.sum_apply,tested_pure,map_smul,smul_eq_mul,
    ContinuousLinearMap.comp_apply,mul_comm]

theorem transform_action (h : Biholomorphic F G U V) (T : Current V) (v : Alg n)
    (η : Field (Test U) n) :
    action U (transform h T v) η = action V (T ⊗ₜ[ℂ] v) (pullTest h.symm η) := by
  induction η using TensorProduct.inductionOn with
  | tmul φ a =>
    rw [action_tested,action_pure,← weightMap_top]
    exact tested_transform h T v φ ((density n).comp (LinearMap.mulRight ℂ a))
  | add x y hx hy => rw [map_add,hx,hy,← map_add,← map_add]

end Transport
end ANNS.ChapterIII.Bidegree
