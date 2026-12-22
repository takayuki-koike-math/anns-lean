module

public import ANNS.ChapterIII.MultiplyTests

/-! # ANNS III.2.100. Twice integrating by parts against a pure closed current, including the graded sign -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000

namespace ANNS.ChapterIII.Bidegree.Frame

open Complex ExteriorAlgebra ComplexTangent Matrix Positivity OneOne
open ComplexGeometry.Atlas.Paired
open scoped ComplexConjugate Classical ComplexOrder Matrix

variable {n m d p q k : ℕ}

open TopologicalSpace Filter Set
open scoped ContDiff Topology TensorProduct

variable {Ω : Opens (H n)}

open TensorProduct
variable {T : Field (Test Ω) n →ₗ[ℂ] ℂ}

open WithFrame WithFrame.Connection

theorem test_leibniz (s : Side) {α : Local Ω} (h : α ∈ degree Ω p q)
    (η : Field (Test Ω) n) :
    onTests Ω s (multiply α η) = multiply (onForms Ω s α) η +
      (-1:ℂ)^(p+q) • multiply α (onTests Ω s η) := by
  apply includeForm_injective Ω
  rw [includeForm_derivative,include_multiply,partial_wedge s h,map_add,map_smul,
    include_multiply,include_multiply,includeForm_derivative]

theorem multiply_smul (c : ℂ) (α : Local Ω) (η : Field (Test Ω) n) :
    multiply (c • α) η = c • multiply α η := by
  apply includeForm_injective Ω
  rw [include_multiply,map_smul,include_multiply,smul_mul_assoc]

theorem multiply_neg (α : Local Ω) (η : Field (Test Ω) n) :
    multiply (-α) η = - multiply α η := by
  apply includeForm_injective Ω
  rw [include_multiply,map_neg,include_multiply]
  apply evaluate_ext
  intro x _
  rw [wedge_eval,map_neg,map_neg,wedge_eval,neg_mul]

theorem by_parts (h : PartialStokes T) (f : Scalar Ω) (η : Field (Test Ω) n) :
    T (multiply (scalar Ω f) (onTests Ω .hol (onTests Ω .anti η))) =
      T (multiply (onForms Ω .hol (onForms Ω .anti (scalar Ω f))) η) := by
  have h₁ := h .hol (multiply (scalar Ω f) (onTests Ω .anti η))
  have h₂ := h .anti (multiply (onForms Ω .hol (scalar Ω f)) η)
  have ht : onForms Ω .hol (scalar Ω f) ∈ degree Ω 1 0 :=
    hol_shift _ (scalar_degree f)
  have he := eq_neg_of_add_eq_zero_right (mixed_forms Ω (scalar Ω f))
  rw [test_leibniz .hol (scalar_degree f),map_add,map_smul] at h₁
  rw [test_leibniz .anti ht,he,multiply_neg,map_add,map_neg,map_smul] at h₂
  norm_num at h₁ h₂
  linear_combination h₁ + h₂

end ANNS.ChapterIII.Bidegree.Frame
