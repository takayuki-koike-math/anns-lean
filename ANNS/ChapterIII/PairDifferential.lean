module

public import ANNS.ChapterIII.PairAdjoint
public import ANNS.ChapterIII.HermitianMatrixRule

/-! # ANNS III.2.20. Differentiating the scalar pairing in all total degrees. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.Bidegree.WithFrame

open Complex ComplexTangent TopologicalSpace Filter Set
open scoped ComplexConjugate Classical ContDiff Topology TensorProduct
open TensorProduct OneOne Jacobian Wirtinger Levi

variable {n m p q r s : ℕ} {U : Opens (H n)} {V : Opens (H m)} {x : H n} {F : H n → H m}

namespace Connection

open Matrix

variable {k l : ℕ}

theorem total_product {u : Local U} (hu : u ∈ totalDegree U k) (v : Local U) :
    d (direction U) (u*v) =
      d (direction U) u * v + ((-1:ℂ)^k) • (u * d (direction U) v) := by
  induction hu using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨p,q,e,h⟩ := h
    rw [← e]
    exact exterior_wedge h v
  | zero => simp
  | add _ _ _ _ h g =>
    rw [add_mul,map_add,h,g,map_add,add_mul,add_mul,smul_add]
    abel
  | smul c w _ h =>
    rw [smul_mul_assoc,map_smul,h,map_smul,smul_add,smul_mul_assoc,smul_mul_assoc,
      smul_comm c ((-1:ℂ)^k)]

theorem contracted_d {u : Column U r} (hu : ∀ i, u i ∈ totalDegree U k) (v : Column U r) :
    d (direction U) (contracted u v) =
      contracted (exterior U r u) v + ((-1:ℂ)^k) • contracted u (exterior U r v) := by
  simp only [contracted,map_sum,exterior_apply,Finset.smul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [total_product (hu i),cbar_d]

theorem matrix_total {M : Table U r s} (hM : Typed 0 0 M) {u : Column U s}
    (hu : ∀ i, u i ∈ totalDegree U k) (i : Fin r) :
    (M *ᵥ u) i ∈ totalDegree U k := by
  change (∑ j, M i j * u j) ∈ _
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  have h := total_wedge (total_mem (hM i j) rfl) (hu j)
  rwa [Nat.zero_add] at h

theorem MetricRule.pair {M Γ : Square U r} (h : MetricRule M Γ)
    (hM : Typed 0 0 M) (hΓ : IsOne Γ) {u : Column U r} (hu : ∀ i, u i ∈ totalDegree U k)
    (v : Column U r) :
    d (direction U) (pairing M u v) =
      pairing M (operate Γ u) v + ((-1:ℂ)^k) • pairing M u (operate Γ v) := by
  rw [pairing,contracted_d (matrix_total hM hu),hM.diff_apply,h,Matrix.add_mulVec,
    ← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,contracted_left,contracted_left,
    transfer_one hΓ (matrix_total hM hu),operate_apply,operate_apply,pairing,
    Matrix.mulVec_add,contracted_left,pairing,contracted_right,smul_add]
  abel

end Connection

end ANNS.ChapterIII.Bidegree.WithFrame
