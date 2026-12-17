module

public import ANNS.ChapterIII.DifferentialC
public import ANNS.ChapterIII.HessianForms
public import ANNS.ChapterIII.HessianTrace

/-! # ANNS III.1.11. Vanishing of the two-form, the Hessian and d dᶜ -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 395000

namespace ANNS.ChapterIII.Bidegree

open Complex
open scoped ComplexConjugate Classical

open ComplexTangent TopologicalSpace Filter Set
open scoped ContDiff Topology
open scoped TensorProduct

variable {n p q : ℕ}

open Levi OneOne
variable {Ω : Opens (H n)} {x : H n}

theorem ddc_evaluate (f : Scalar Ω) (hx : x ∈ Ω) :
    evaluate Ω x (d (direction Ω) (dc (direction Ω) (f ⊗ₜ[ℂ] 1))) =
      (2 * (Real.pi:ℂ))⁻¹ • ppForm singleRow (hessian f.val x) := by
  rw [ddc_forms,← iddbar_form f hx, map_smul,map_smul, smul_smul,
    div_eq_inv_mul]

theorem ppForm_zero_iff (A : Mat n) : ppForm singleRow A = 0 ↔ A = 0 := by
  have hz : ppForm singleRow (0 : Mat n) = 0 := by simp [ppForm]
  simpa only [hz] using (ppForm_single_injective n).eq_iff (a := A) (b := 0)

theorem ddc_zero_iff (f : Scalar Ω) (hx : x ∈ Ω) :
    evaluate Ω x (d (direction Ω) (dc (direction Ω) (f ⊗ₜ[ℂ] 1))) = 0 ↔
      hessian f.val x = 0 := by
  have hπ : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [ddc_evaluate f hx,smul_eq_zero,or_iff_right
    (inv_ne_zero (mul_ne_zero two_ne_zero hπ)),ppForm_zero_iff]

theorem ddbar_zero_iff (f : Scalar Ω) (hx : x ∈ Ω) :
    evaluate Ω x (onForms Ω .hol (onForms Ω .anti (f ⊗ₜ[ℂ] 1))) = 0 ↔
      hessian f.val x = 0 := by
  rw [← ppForm_zero_iff,← iddbar_form f hx,map_smul,smul_eq_zero,or_iff_right I_ne_zero]

theorem harmonic_of_ddc (f : Scalar Ω) (hx : x ∈ Ω)
    (h : evaluate Ω x (d (direction Ω) (dc (direction Ω) (f ⊗ₜ[ℂ] 1))) = 0) :
    annsLaplacian f.val x = 0 :=
  harmonic_of_zero ((scalar_smooth f hx).of_le (by simp)) ((ddc_zero_iff f hx).mp h)

end ANNS.ChapterIII.Bidegree
