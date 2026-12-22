module

public import ANNS.ChapterIII.FrameSubdeterminants

/-! # ANNS III.2.100. Induced Euclidean volume on a complex tangent plane, including critical points -/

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

def J (L : H p →L[ℂ] H n) : ℝ :=
  ∑ K : Index p n, normSq (selector K * LinearMap.toMatrix' L.toLinearMap).det

theorem J_nonneg (L : H p →L[ℂ] H n) : 0 ≤ J L :=
  Finset.sum_nonneg (fun _ _ ↦ normSq_nonneg _)

theorem J_gram (L : H p →L[ℂ] H n) :
    let M := LinearMap.toMatrix' L.toLinearMap
    (J L : ℂ) = (Mᴴ * M).det := by
  intro M
  rw [cauchy_binet,J,ofReal_sum]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  have he : (selector K)ᵀ = (selector K)ᴴ := by
    ext i j
    simp [selector,Matrix.one_apply]
  rw [he,← conjTranspose_mul,det_conjTranspose,mul_comm]
  exact (Complex.mul_conj _).symm

def traceForm (p n : ℕ) : Alg n :=
  ((2:ℂ)^p)⁻¹ • ∑ K : Index p n,test (selector K)

theorem trace_value (L : H p →L[ℂ] H n) :
    realize (p*2) (traceForm p n) (fun i ↦ L (paired p i)) = (J L : ℂ) := by
  rw [traceForm,realize_apply,map_smul,map_sum,smul_eq_mul,J,ofReal_sum]
  simp_rw [← realize_apply,test_value]
  rw [← Finset.mul_sum,inv_mul_cancel_left₀ (by positivity)]

theorem minor_bound (K : Index p n) (L : H p →L[ℂ] H n) :
    ‖(selector K * LinearMap.toMatrix' L.toLinearMap).det‖ ^ 2 ≤ J L := by
  rw [← Complex.normSq_eq_norm_sq]
  exact Finset.single_le_sum (f := fun U : Index p n ↦
    normSq (selector U * LinearMap.toMatrix' L.toLinearMap).det)
    (fun _ _ ↦ normSq_nonneg _) (Finset.mem_univ K)

end ANNS.ChapterIII.Bidegree.Frame
