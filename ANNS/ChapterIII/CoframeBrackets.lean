module

public import ANNS.ChapterIII.CoframeSlots

/-! # ANNS III.2.106. The four algebraic commutators underlying (179) -/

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

theorem ch_L (i : Fin n) (v : Alg n) :
    ch i (L n v) = L n (ch i v) + I • ea i v := by
  have he (j : Fin n) : ch i (eh j (ea j v)) =
      eh j (ea j (ch i v)) + if i = j then ea j v else 0 := by
    rw [ch_eh,ch_ea,map_neg,sub_neg_eq_add,add_comm]
  simp only [L_apply,map_smul,map_sum,he,Finset.sum_add_distrib,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true,smul_add]

theorem ca_L (i : Fin n) (v : Alg n) :
    ca i (L n v) = L n (ca i v) - I • eh i v := by
  have he (j : Fin n) : ca i (eh j (ea j v)) =
      eh j (ea j (ca i v)) - if i = j then eh j v else 0 := by
    rw [ca_eh,ca_ea,map_sub,neg_sub,apply_ite (eh j),map_zero]
  simp only [L_apply,map_smul,map_sum,he,Finset.sum_sub_distrib,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true,smul_sub]

theorem Λ_eh (i : Fin n) (v : Alg n) :
    Λ n (eh i v) = eh i (Λ n v) - I • ca i v := by
  have he (j : Fin n) : ca j (ch j (eh i v)) =
      eh i (ca j (ch j v)) + if j = i then ca j v else 0 := by
    rw [ch_eh,map_sub,apply_ite (ca j),map_zero,ca_eh,sub_neg_eq_add,add_comm]
  simp only [Λ_apply,map_smul,map_sum,he,Finset.sum_add_distrib,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,smul_add]
  rw [neg_smul,neg_smul,sub_eq_add_neg]

theorem Λ_ea (i : Fin n) (v : Alg n) :
    Λ n (ea i v) = ea i (Λ n v) + I • ch i v := by
  have he (j : Fin n) : ca j (ch j (ea i v)) =
      ea i (ca j (ch j v)) - if j = i then ch j v else 0 := by
    rw [ch_ea,map_neg,ca_ea,neg_sub]
  simp only [Λ_apply,map_smul,map_sum,he,Finset.sum_sub_distrib,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,smul_sub]
  rw [sub_eq_add_neg,neg_smul,neg_smul,neg_neg]

end ANNS.ChapterIII.Bidegree.FiberHodge
