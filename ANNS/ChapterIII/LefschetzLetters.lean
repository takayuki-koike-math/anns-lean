module

public import ANNS.ChapterIII.HodgeLetterSign
public import ANNS.ChapterIII.DeleteFactor

/-! # ANNS III.2.106. Commutators for covectors and the entire (1,0)-connection matrix -/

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

open TopologicalSpace Filter Set
open WithFrame.Connection

variable {U V : Opens (H n)} {x : H n} {a : H n → Mat n}
    {P Q : Mat n → Module.End ℂ (Alg n)}


theorem bracket_hol (i : Fin n) (w : Alg n) :
    Λ n (basisGen .hol i * w) - basisGen .hol i * Λ n w =
      I • hodge n (basisGen .hol i * hodge n w) := by
  rw [← eh_mul,← eh_mul,← eh_mul,Λ_eh,hodge_eh,smul_neg]
  abel

theorem bracket_anti (i : Fin n) (w : Alg n) :
    Λ n (basisGen .anti i * w) - basisGen .anti i * Λ n w =
      (-I) • hodge n (basisGen .anti i * hodge n w) := by
  rw [← ea_mul,← ea_mul,← ea_mul,Λ_ea,hodge_ea,smul_neg,neg_smul,neg_neg]
  abel

theorem bracket_one_form (hu : ofType 1 0 u) (w : Alg n) :
    Λ n (u*w) - u * Λ n w = I • hodge n (u * hodge n w) := by
  refine type_induction (fun u ↦ Λ n (u*w) - u * Λ n w =
    I • hodge n (u * hodge n w)) ?_ ?_ ?_ ?_ hu
  · intro J K
    rw [blade,← monomial_basis,indexed,letters_nil,mul_one,
      ← Fin.cons_self_tail (J : Fin 1 → Fin n),letters_cons,letters_nil,mul_one]
    exact bracket_hol _ _
  · simp
  · intro a b ha hb
    rw [add_mul,map_add,add_mul,add_sub_add_comm,ha,hb,add_mul,map_add,smul_add]
  · intro c a ha
    rw [smul_mul_assoc,map_smul,smul_mul_assoc,← smul_sub,ha,smul_mul_assoc,map_smul,
      smul_comm c I]

end ANNS.ChapterIII.Bidegree.FiberHodge
