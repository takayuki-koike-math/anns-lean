module

public import ANNS.ChapterI.ExteriorCoefficientPairing
public import ANNS.ChapterI.FiniteFormModel
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! # The actual coefficient Hermitian pairing as a continuous real bilinear map

The coefficient pairing is complex-linear in the first entry and conjugate-linear
in the second. Its real bilinear realization permits direct use of mathlib's
Haar integration-by-parts theorem in every finite dimension.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Module MeasureTheory
open scoped Classical ComplexConjugate

namespace ANNS.ExteriorSymbol

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] (b : Basis ι ℝ E) (p : ℕ)

theorem coefficientPair_add_left (a₁ a₂ c : E [⋀^Fin p]→L[ℝ] ℂ) :
    coefficientPair b p (a₁+a₂) c=coefficientPair b p a₁ c+coefficientPair b p a₂ c := by
  simp [coefficientPair,rawPair,add_mul,Finset.sum_add_distrib,mul_add]

theorem coefficientPair_add_right (a c₁ c₂ : E [⋀^Fin p]→L[ℝ] ℂ) :
    coefficientPair b p a (c₁+c₂)=coefficientPair b p a c₁+coefficientPair b p a c₂ := by
  simp [coefficientPair,rawPair,mul_add,Finset.sum_add_distrib]

theorem coefficientPair_smul_left (z : ℂ) (a c : E [⋀^Fin p]→L[ℝ] ℂ) :
    coefficientPair b p (z • a) c=z*coefficientPair b p a c := by
  simp [coefficientPair,rawPair,smul_eq_mul,mul_assoc,← Finset.mul_sum,mul_left_comm]

theorem coefficientPair_smul_right (z : ℂ) (a c : E [⋀^Fin p]→L[ℝ] ℂ) :
    coefficientPair b p a (z • c)=conj z*coefficientPair b p a c := by
  simp [coefficientPair,rawPair,smul_eq_mul,← Finset.mul_sum,mul_left_comm]

theorem coefficientPair_real_smul_left (r : ℝ) (a c : E [⋀^Fin p]→L[ℝ] ℂ) :
    coefficientPair b p (r • a) c=r • coefficientPair b p a c := by
  simp [coefficientPair,rawPair,Complex.real_smul,mul_assoc,← Finset.mul_sum,mul_left_comm]

theorem coefficientPair_real_smul_right (r : ℝ) (a c : E [⋀^Fin p]→L[ℝ] ℂ) :
    coefficientPair b p a (r • c)=r • coefficientPair b p a c := by
  simp [coefficientPair,rawPair,Complex.real_smul,← Finset.mul_sum,mul_left_comm]

variable [FiniteDimensional ℝ E]

def coefficientPairBilinear :
    (E [⋀^Fin p]→L[ℝ] ℂ) →L[ℝ] (E [⋀^Fin p]→L[ℝ] ℂ) →L[ℝ] ℂ := by
  letI := ExteriorPairing.finiteDimensional_form (E := E) (F := ℂ) (κ := Fin p)
  letI : FiniteDimensional ℝ (E [⋀^Fin p]→L[ℝ] ℂ) := Module.Finite.trans ℂ _
  exact LinearMap.toContinuousLinearMap
    { toFun := fun a ↦
        ({ toFun := coefficientPair b p a
           map_add' := coefficientPair_add_right b p a
           map_smul' := fun r c ↦ coefficientPair_real_smul_right b p r a c } :
          (E [⋀^Fin p]→L[ℝ] ℂ) →ₗ[ℝ] ℂ).toContinuousLinearMap
      map_add' := fun a₁ a₂ ↦ by
        ext c
        exact coefficientPair_add_left b p a₁ a₂ c
      map_smul' := fun r a ↦ by
        ext c
        exact coefficientPair_real_smul_left b p r a c }

theorem coefficientPairBilinear_apply (a c : E [⋀^Fin p]→L[ℝ] ℂ) :
    coefficientPairBilinear b p a c=coefficientPair b p a c := rfl

omit [FiniteDimensional ℝ E] in
theorem coefficientPair_conj_symm (a c : E [⋀^Fin p]→L[ℝ] ℂ) :
    conj (coefficientPair b p a c)=coefficientPair b p c a := by
  simp [coefficientPair,rawPair,mul_comm]

omit [FiniteDimensional ℝ E] in
theorem coefficientPair_self_real (a : E [⋀^Fin p]→L[ℝ] ℂ) :
    coefficientPair b p a a=
      (((p.factorial : ℝ)⁻¹ * ∑ t : Fin p → ι,‖a (b ∘ t)‖^2 : ℝ) : ℂ) := by
  simp [coefficientPair,rawPair,Complex.mul_conj,Complex.normSq_eq_norm_sq]

omit [FiniteDimensional ℝ E] in
theorem coefficientPair_self_re (a : E [⋀^Fin p]→L[ℝ] ℂ) :
    (coefficientPair b p a a).re=(p.factorial : ℝ)⁻¹ * ∑ t : Fin p → ι,‖a (b ∘ t)‖^2 := by
  rw [coefficientPair_self_real]
  rfl

omit [FiniteDimensional ℝ E] in
theorem coefficientPair_self_nonneg (a : E [⋀^Fin p]→L[ℝ] ℂ) :
    0 ≤ (coefficientPair b p a a).re := by
  rw [coefficientPair_self_re]
  positivity

omit [FiniteDimensional ℝ E] in
theorem coefficientPair_self_eq_zero (a : E [⋀^Fin p]→L[ℝ] ℂ) :
    coefficientPair b p a a=0 ↔ a=0 := by
  constructor
  · intro h
    have hsum : ∑ t : Fin p → ι,‖a (b ∘ t)‖^2=0 := by
      have h' := congrArg Complex.re h
      rw [coefficientPair_self_re] at h'
      have hp : (p.factorial : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p))
      exact (mul_eq_zero.mp h').resolve_left hp
    have heval := (Finset.sum_eq_zero_iff_of_nonneg (fun t _ ↦ sq_nonneg ‖a (b ∘ t)‖)).mp hsum
    apply ExteriorPairing.formCoefficients_injective b
    funext t
    change a (b ∘ t)=0
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (heval t (Finset.mem_univ t)))
  · rintro rfl
    simp [coefficientPair,rawPair]

omit [FiniteDimensional ℝ E] in
theorem coefficientPair_self_re_eq_zero (a : E [⋀^Fin p]→L[ℝ] ℂ) :
    (coefficientPair b p a a).re=0 ↔ a=0 := by
  constructor
  · intro h
    apply (coefficientPair_self_eq_zero b p a).mp
    apply Complex.ext
    · exact h
    · rw [coefficientPair_self_real]
      rfl
  · rintro rfl
    simp [coefficientPair,rawPair]

end ANNS.ExteriorSymbol
