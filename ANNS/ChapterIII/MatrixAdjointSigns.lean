module

public import ANNS.ChapterIII.WedgeAdjoint

/-! # ANNS III.2.20. Transpose signs in exterior matrix products. -/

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

theorem zero_comm {a : Local U} (ha : a ∈ degree U 0 0) (v : Local U) : a * v = v * a := by
  obtain ⟨f,rfl⟩ := zero_form.mp ha
  exact scalar_comm f v

variable {L : Table U r s} {K : Table U s k}

theorem adj_mul_left (h : Typed 0 0 L) (K : Table U s k) :
    adj (L*K) = adj K * adj L := by
  apply Matrix.ext
  intro i j
  rw [adj_apply,Matrix.mul_apply,Matrix.mul_apply,map_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by
    rw [map_mul,adj_apply,adj_apply,zero_comm (cbar_degree (h j a))]

theorem adj_mul_right (L : Table U r s) (h : Typed 0 0 K) :
    adj (L*K) = adj K * adj L := by
  apply Matrix.ext
  intro i j
  rw [adj_apply,Matrix.mul_apply,Matrix.mul_apply,map_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by
    rw [map_mul,adj_apply,adj_apply,zero_comm (cbar_degree (h a i))]

theorem IsOne.adjoint (h : IsOne L) : IsOne (adj L) := by
  intro i j
  obtain ⟨a,ha,b,hb,he⟩ := h j i
  rw [adj_apply,he,map_add]
  exact (anti_one (cbar_degree ha)).add (hol_one (cbar_degree hb))

theorem adj_mul_one (h : IsOne L) (t : IsOne K) :
    adj (L*K) = -(adj K * adj L) := by
  apply Matrix.ext
  intro i j
  rw [adj_apply,Matrix.mul_apply,Matrix.neg_apply,Matrix.mul_apply,map_sum,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun a _ ↦ by
    rw [map_mul]
    exact one_swap (h.adjoint a j) (t.adjoint i a)

end Connection

end ANNS.ChapterIII.Bidegree.WithFrame
