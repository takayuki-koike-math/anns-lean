module

public import ANNS.ChapterIII.WedgeMetricPair

/-! # ANNS III.2.20. Transferring endomorphisms between the two slots with the degree sign. -/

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

theorem total_move {a u : Local U} (ha : OneForm a) (hu : u ∈ totalDegree U k) :
    a * u = ((-1:ℂ)^k) • (u*a) := by
  induction hu using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨p,q,e,h⟩ := h
    rw [← e]
    exact one_move ha h
  | zero => simp
  | add _ _ _ _ h g => rw [mul_add,add_mul,smul_add,h,g]
  | smul c v _ h => rw [mul_smul_comm,h,smul_mul_assoc,smul_comm c ((-1:ℂ)^k)]

theorem transfer {G : Table U r s} (hG : Typed 0 0 G) (u : Column U r) (v : Column U s) :
    contracted (adj G *ᵥ u) v = contracted u (G *ᵥ v) := by
  simp only [contracted,Matrix.mulVec,dotProduct,Finset.sum_mul,map_sum,map_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [zero_comm (hG.adjoint j i),adj_apply,mul_assoc]

theorem transfer_one {G : Table U r s} (hG : IsOne G) {u : Column U r}
    (hu : ∀ i, u i ∈ totalDegree U k) (v : Column U s) :
    contracted (adj G *ᵥ u) v = ((-1:ℂ)^k) • contracted u (G *ᵥ v) := by
  simp only [contracted,Matrix.mulVec,dotProduct,Finset.sum_mul,map_sum,map_mul,Finset.mul_sum,
    Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [total_move (hG.adjoint j i) (hu i),smul_mul_assoc,adj_apply,mul_assoc]

theorem pairing_change {G M N : Square U r} (hG : Typed 0 0 G)
    (h : N = adj G * M * G) (u v : Column U r) :
    pairing M (G *ᵥ u) (G *ᵥ v) = pairing N u v := by
  rw [pairing,pairing,h,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,transfer hG]

theorem pairing_pull (h : Substitution F U V) (N : Square V r) (u v : Column V r) :
    pull h (pairing N u v) = pairing (pullM h r N) (pullC h r u) (pullC h r v) := by
  rw [pairing,pairing,contracted_pull,pull_mulVec]

end Connection

end ANNS.ChapterIII.Bidegree.WithFrame
