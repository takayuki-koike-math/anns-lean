module

public import ANNS.ChapterIII.RadialPotential

/-! # ANNS III.2.26. The complex bilinear pairing and the Euclidean square norm -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.FubiniStudy

open Complex ComplexTangent TopologicalSpace Filter Set
open scoped ComplexConjugate Classical ContDiff Topology TensorProduct
open TensorProduct OneOne Jacobian Wirtinger Levi

variable {n m p q r s : ℕ} {U : Opens (H n)} {V : Opens (H m)} {x : H n} {F : H n → H m}

open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open scoped ComplexOrder Matrix

theorem sq_smul (c : ℂ) (v : H n) : sq (c • v) = ‖c‖ ^ 2 * sq v := by
  simp only [sq,Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow,Finset.mul_sum]

theorem sq_star (v : H n) : sq (star v) = sq v := by
  simp [sq]

theorem pairing_bound (a v : H n) : ‖a ⬝ᵥ v‖ ^ 2 ≤ sq a * sq v := by
  have h : ‖a ⬝ᵥ v‖ ≤ ∑ i, ‖a i‖ * ‖v i‖ := by
    simpa only [dotProduct,norm_mul] using
      norm_sum_le (Finset.univ : Finset (Fin n)) (fun i ↦ a i * v i)
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq _ (fun i ↦ ‖a i‖) (fun i ↦ ‖v i‖))

theorem pairing_star (a : H n) : a ⬝ᵥ star a = (sq a : ℂ) :=
  (sq_coe _).symm

def minimal (a : H n) (c : ℂ) : H n := (c / (sq a : ℂ)) • star a

theorem pairing_minimal {a : H n} (ha : a ≠ 0) (c : ℂ) : a ⬝ᵥ minimal a c = c := by
  rw [minimal,dotProduct_smul,pairing_star,smul_eq_mul,div_mul_cancel₀ _ (by
    exact_mod_cast (sq_pos ha).ne')]

theorem minimal_sq (a : H n) (c : ℂ) : sq (minimal a c) = ‖c‖ ^ 2 / sq a := by
  rw [minimal,sq_smul,sq_star,norm_div,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _),
    div_pow]
  by_cases h : sq a = 0
  · simp [h]
  field_simp

theorem quotient_sq {a : H n} (ha : a ≠ 0) (c : ℂ) :
    IsLeast (sq '' {v | a ⬝ᵥ v = c}) (‖c‖ ^ 2 / sq a) := by
  refine ⟨⟨minimal a c,pairing_minimal ha c,minimal_sq a c⟩,?_⟩
  rintro _ ⟨v,rfl : a ⬝ᵥ v = c,rfl⟩
  rw [div_le_iff₀ (sq_pos ha),mul_comm]
  exact pairing_bound _ _

end ANNS.ChapterIII.FubiniStudy
