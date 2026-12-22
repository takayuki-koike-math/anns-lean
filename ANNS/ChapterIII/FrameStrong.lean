module

public import ANNS.ChapterIII.FrameSemipositive

/-! # ANNS III.2.96. Elementary tests of III.1.5 and arbitrary strong sums of III.1.6 -/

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

theorem test_value (L : H p →L[ℂ] H n) (A : Matrix (Fin p) (Fin n) ℂ) :
    realize (p * 2) (test A) (fun i ↦ L (paired p i)) =
      (2 : ℂ)^p * (normSq (A * LinearMap.toMatrix' L.toLinearMap).det : ℂ) :=
  pair_value L A

theorem test_nonneg (L : H p →L[ℂ] H n) (A : Matrix (Fin p) (Fin n) ℂ) :
    0 ≤ realize (p * 2) (test A) (fun i ↦ L (paired p i)) := by
  rw [test_value]
  exact mul_nonneg (pow_nonneg (by norm_num) _)
    ((nonneg_iff_coeff _).mpr ⟨_,normSq_nonneg _,rfl⟩)

theorem strong_nonneg (L : H p →L[ℂ] H n) {v : Alg n} (hv : StrongAt p v) :
    0 ≤ realize (p * 2) v (fun i ↦ L (paired p i)) := by
  obtain ⟨k,c,f,hc,rfl⟩ := hv
  rw [realize_apply,map_sum]
  refine Finset.sum_nonneg (fun i _ ↦ ?_)
  rw [map_smul,smul_eq_mul]
  exact mul_nonneg ((nonneg_iff_coeff _).mpr ⟨c i,hc i,rfl⟩)
    ((realize_apply _ _).symm ▸ test_nonneg L (Matrix.of (f i)))

theorem test_strong (A : Matrix (Fin p) (Fin n) ℂ) :
    StrongAt p (test A) :=
  ⟨1,fun _ ↦ 1,fun _ ↦ A.row,fun _ ↦ zero_le_one,by simp [test]⟩

end ANNS.ChapterIII.Bidegree.Frame
