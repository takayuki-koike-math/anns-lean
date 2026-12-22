module

public import ANNS.ChapterIII.DensityDualNakano

/-! # ANNS III.2.110. The curvature quadratic form on the vectors of contracted coefficients -/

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

set_option maxRecDepth 4096

def contracted (u : Alg n) (S : Idx n) : H n :=
  fun i ↦ (exteriorBasis n).repr (ca i u) S

def slotEnergy (R : Mat n) (v : Alg n) (S : Idx n) : ℂ :=
  star (contracted v S) ⬝ᵥ Rᵀ *ᵥ contracted v S

theorem slotEnergy_nonneg (hr : R.PosSemidef) (v : Alg n) (S : Idx n) :
    0 ≤ slotEnergy R v S :=
  hr.transpose.dotProduct_mulVec_nonneg _

theorem dual_energy (h : ∀ i,0 < γ i) (R : Mat n) (hv : ofType n (q+1) v) :
    gram (lineOperator (diag γ) R (dualMap (diag γ) v)) v =
      ∑ S,(antiFactor γ S : ℂ) * slotEnergy R v S := by
  have hc (j : Fin n) (t : Alg n) : gram (ea j t) v = gram t (ca j v) :=
    adjoint_create (anti j) _ _
  rw [line_dual h R hv]
  simp only [gram_sum,gram_smul,hc]
  simp only [gram,dual_diagonal_read h (ca_type _ hv),slotEnergy,contracted,
    dotProduct,mulVec,Pi.star_apply,star_def,transpose_apply,Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

theorem unit_energy (R : Mat n) (hv : ofType n (q+1) v) :
    gram (lineOperator 1 R v) v = ∑ S,slotEnergy R v S := by
  have he := dual_energy (γ := fun _ ↦ 1) (fun _ ↦ zero_lt_one) R hv
  have hh : diag (fun _ : Fin n ↦ 1) = 1 := by simp [diag]
  simpa only [hh,dualMap_one,antiFactor,Finset.prod_const_one,Complex.ofReal_one,
    one_mul] using he

theorem energy_nonneg (hr : R.PosSemidef) (hv : ofType n (q+1) v) :
    0 ≤ gram (lineOperator 1 R v) v := by
  rw [unit_energy R hv]
  exact Finset.sum_nonneg fun S _ ↦ slotEnergy_nonneg hr _ S

theorem energy_increases (h : ∀ i,1 ≤ γ i) (hr : R.PosSemidef) (hv : ofType n (q+1) v) :
    gram (lineOperator 1 R v) v ≤ gram (lineOperator (diag γ) R (dualMap (diag γ) v)) v := by
  rw [unit_energy R hv,dual_energy (fun i ↦ zero_lt_one.trans_le (h i)) R hv]
  refine Finset.sum_le_sum fun S _ ↦ ?_
  exact le_mul_of_one_le_left (slotEnergy_nonneg hr _ S)
    (Complex.le_def.mpr ⟨antiFactor_ge h S,rfl⟩)

end ANNS.ChapterIII.Bidegree.FiberHodge
