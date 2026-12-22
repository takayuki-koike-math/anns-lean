module

public import ANNS.ChapterIII.SmallestEigenSum

/-! # ANNS III.2.109. Diagonal multipliers and lower bounds on their quadratic forms -/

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

variable {G R B : Mat n} {γ : Fin n → ℝ}

theorem diagonal_read (T : Module.End ℂ (Alg n)) (c : Idx n → ℂ)
    (ht : ∀ S,T (blade S) = c S • blade S) (v : Alg n) (S : Idx n) :
    (exteriorBasis n).repr (T v) S = c S * (exteriorBasis n).repr v S := by
  rw [← (exteriorBasis n).sum_repr v,map_sum]
  simp only [map_smul, show ∀ U,(exteriorBasis n) U = blade U from fun _ ↦ rfl,
    ht]
  simp [blade,Finsupp.single_apply,eq_comm,mul_comm]

theorem diagonal_lower (T : Module.End ℂ (Alg n)) (c : Idx n → ℝ)
    (ht : ∀ S,T (blade S) = (c S : ℂ) • blade S) (v : Alg n) (a : ℝ)
    (he : ∀ S,(exteriorBasis n).repr v S ≠ 0 → a ≤ c S) :
    (a : ℂ) * gram v v ≤ gram (T v) v := by
  rw [gram,gram,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [diagonal_read T (fun S ↦ (c S : ℂ)) ht, mul_assoc]
  by_cases h : (exteriorBasis n).repr v i = 0
  · simp [h]
  exact mul_le_mul_of_nonneg_right (Complex.le_def.mpr ⟨he i h,rfl⟩)
    (by rw [Complex.mul_conj]; exact Complex.nonneg_iff.mpr ⟨Complex.normSq_nonneg _,rfl⟩)

theorem top_diagonal_lower (e : q ≤ n) (h : Monotone γ) (hv : ofType n q v) :
    (firstSum γ e : ℂ) * gram v v ≤ gram (lineOperator 1 (diag γ) v) v := by
  refine diagonal_lower _ _ (diagonal_eigenvector γ) _ _ fun S hS ↦ ?_
  obtain ⟨r,s,J,K,rfl⟩ := exterior_decode S
  by_cases ht : (r,s) = (n,q)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj ht
    rw [chargeOf_top]
    exact firstSum_le e h K
  have hx := LinearMap.mem_ker.mp (outside_degree ht J K hv)
  rw [readCoeff_apply,smul_eq_mul,mul_one] at hx
  exact (hS hx).elim

end ANNS.ChapterIII.Bidegree.FiberHodge
