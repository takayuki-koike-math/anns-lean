module

public import ANNS.ChapterIII.HardyOrthogonality

/-! # ANNS III.1, formula (116). Orthogonal expansion of a finite polynomial -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

namespace ANNS.ChapterIII.Hardy

open Filter Set Metric
open scoped Topology NNReal Classical
open MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate Pointwise
variable {ι : Type} [Fintype ι]

theorem norm_sq_as_complex (x : ℂ) : (↑(‖x‖ ^ 2) : ℂ) = x * conj x := by
  rw [mul_comm,Complex.conj_mul',Complex.ofReal_pow]

def moment (a : ι → ℕ) := ∫ z : S ι, ‖mono a z‖ ^ 2 ∂area ι

theorem moment_complex (a : ι → ℕ) :
    (moment a : ℂ) = ∫ z : S ι, mono a z * conj (mono a z) ∂area ι := by
  unfold moment
  rw [← integral_complex_ofReal]
  simp only [norm_sq_as_complex]

theorem mono_int (a : ι → ℕ) : Integrable (fun z : S ι ↦ ‖mono a z‖ ^ 2) (area ι) :=
  (((mono_continuous a).comp continuous_subtypeVal).norm.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem orthogonal_expansion (T : Finset (ι → ℕ)) (c : (ι → ℕ) → ℂ) :
    (∫ z : S ι, ‖∑ a ∈ T, c a * mono a z‖ ^ 2 ∂area ι) =
      ∑ a ∈ T, ‖c a‖ ^ 2 * moment a := by
  have hi (a b : ι → ℕ) :
      Integrable (fun z : S ι ↦ c a * mono a z * (conj (c b) * conj (mono b z))) (area ι) := by
    have ha : Continuous fun z : S ι ↦ mono a z := (mono_continuous a).comp continuous_subtypeVal
    have hb : Continuous fun z : S ι ↦ mono b z := (mono_continuous b).comp continuous_subtypeVal
    exact (show Continuous _ by fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,Complex.ofReal_sum]
  simp only [norm_sq_as_complex,map_sum,map_mul,Complex.ofReal_mul,Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [integral_finsetSum T (fun i _ ↦ integrable_finsetSum T (fun j _ ↦ hi i j))]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [integral_finsetSum T (fun j _ ↦ hi a j)]
  have term (b : ι → ℕ) :
      (∫ z : S ι, c a * mono a z * (conj (c b) * conj (mono b z)) ∂area ι) =
        (c a * conj (c b)) * ∫ z : S ι, mono a z * conj (mono b z) ∂area ι := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    ring
  rw [Finset.sum_eq_single_of_mem a ha,term,moment_complex]
  exact fun b _ hb ↦ by rw [term,mono_orthogonal hb.symm,mul_zero]

end ANNS.ChapterIII.Hardy
