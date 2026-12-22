module

public import ANNS.ChapterIII.CanonicalCancellation

/-! # ANNS III.2.(182). Hermitian densities of top holomorphic forms with arbitrary coefficient arrays -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.Bidegree.FiberHodge

open Complex ComplexTangent ExteriorAlgebra OneOne
open scoped ComplexConjugate Classical ContDiff Topology TensorProduct ComplexOrder Matrix
open WithFrame WithFrame.Connection.Radial Set.powersetCard

variable {n p q k l r m : ℕ} {S T : Idx n} {v w u : Alg n} {i j : Fin (n+n)}

open Matrix

open WithFrame.Connection Positivity

set_option backward.defeqAttrib.useBackward true

def topVector (v : H r) (n : ℕ) : Coeff n r := fun i ↦ v i • dzStar n

theorem topVector_type (v : H r) (n : ℕ) (i : Fin r) :
    ofType n 0 (topVector v n i) :=
  type_smul _ (canonical_type n)

theorem top_vector_exists {u : Coeff n r} (hu : ∀ j,ofType n 0 (u j)) :
    ∃ v : H r,u = topVector v n := by
  choose a ha using fun j ↦ top_scalar (hu j)
  exact ⟨a,funext ha⟩

theorem top_det_cancel {A : Mat n} (ha : A.PosDef) (M : Mat r)
    {u : Coeff n r} (hu : ∀ j,ofType n 0 (u j)) (w : Coeff n r) :
    A.det * fiber A M u w = fiber 1 M u w := by
  simp only [fiber,metricGram_one,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_left_comm,canonical_cancel ha (hu j)]

theorem canonical_matrix {A : Mat n} (ha : A.PosDef) (M : Mat r) (u w : H r) :
    A.det * fiber A M (topVector u n) (topVector w n) = star w ⬝ᵥ M *ᵥ u := by
  rw [top_det_cancel ha M (topVector_type u n)]
  simp only [fiber,metricGram_one,topVector,gram_smul,gram_smul',canonical_norm,mul_one,
    dotProduct,mulVec,Pi.star_apply,star_def,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

theorem canonical_line {A : Mat n} (ha : A.PosDef) (M : Mat 1) (u : H 1) :
    A.det * fiber A M (topVector u n) (topVector u n) =
      (‖u 0‖^2 : ℝ) * M 0 0 := by
  rw [canonical_matrix ha]
  simp only [dotProduct,mulVec,Fin.sum_univ_one,Pi.star_apply,star_def]
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
  ring

end ANNS.ChapterIII.Bidegree.FiberHodge
