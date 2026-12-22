module

public import ANNS.ChapterIII.CoframeBrackets

/-! # ANNS III.2.105. The degree commutator and Λω = n in a unitary coframe -/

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

theorem count_slot (i : Fin n) (v : Alg n) :
    I • Λ n (eh i (ea i v)) = I • eh i (ea i (Λ n v)) +
      v - eh i (ch i v) - ea i (ca i v) := by
  rw [Λ_eh,Λ_ea,map_add,map_smul,ca_ea,ite_eq_left rfl]
  simp only [smul_sub,smul_add,smul_smul,I_mul_I,neg_smul,one_smul]
  abel

def count (n : ℕ) : Module.End ℂ (Alg n) := ∑ i : Fin (n+n),create i * insertAt i

theorem count_apply (v : Alg n) :
    count n v = ∑ j : Fin n,eh j (ch j v) + ∑ j : Fin n,ea j (ca j v) := by
  rw [count,LinearMap.sum_apply,Fin.sum_univ_add]
  rfl

theorem commutator (v : Alg n) :
    Λ n (L n v) = L n (Λ n v) + (n : ℂ) • v - count n v := by
  rw [L_apply,map_smul,map_sum,Finset.smul_sum]
  simp only [count_slot,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,← Finset.smul_sum,L_apply,count_apply,Nat.cast_smul_eq_nsmul]
  abel

theorem count_blade (S : Idx n) :
    count n (blade S) = (S.card : ℂ) • blade S := by
  rw [count,LinearMap.sum_apply,blade,exteriorBasis,basis_apply,ιMulti_family]
  exact euler_word _

theorem count_type (hv : ofType p q v) : count n v = ((p+q:ℕ) : ℂ) • v := by
  refine type_induction (fun t ↦ count n t = ((p+q:ℕ) : ℂ) • t)
    ?_ (by simp) ?_ ?_ hv
  · intro J K
    rw [count_blade,cardinal]
  · intro a b ha hb
    rw [map_add,ha,hb,smul_add]
  · intro z a ha
    rw [map_smul,ha,smul_comm]

theorem Λ_L (hv : ofType p q v) :
    Λ n (L n v) - L n (Λ n v) = ((n : ℂ) - p - q) • v := by
  rw [commutator,count_type hv,Nat.cast_add,add_smul,sub_smul,sub_smul]
  abel

theorem Λ_omega (n : ℕ) : Λ n (ppForm singleRow (1 : Mat n)) = (n:ℂ) • 1 := by
  rw [← L_one,commutator,Λ_one,map_zero,zero_add,count_apply]
  simp [ch,ca,insert_one]

end ANNS.ChapterIII.Bidegree.FiberHodge
