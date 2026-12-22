module

public import ANNS.ChapterIII.StarBidegree

/-! # ANNS III.2.105. Wedge identity as an equality of top forms, including complex dimension zero -/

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

open Positivity

theorem product_type (hv : ofType p q v) (hw : ofType k l w) :
    ofType (p+k) (q+l) (v*w) := by
  refine type_induction (fun t ↦ ofType (p+k) (q+l) (t*w)) ?_
    (by rw [zero_mul]; exact type_zero)
    (fun a b ha hb ↦ by rw [add_mul]; exact type_add ha hb)
    (fun z a ha ↦ by rw [smul_mul_assoc]; exact type_smul _ ha) hv
  intro J K
  refine type_induction (fun t ↦ ofType (p+k) (q+l) (blade (code J K)*t)) ?_
    (by rw [mul_zero]; exact type_zero)
    (fun a b ha hb ↦ by rw [mul_add]; exact type_add ha hb)
    (fun z a ha ↦ by rw [mul_smul_comm]; exact type_smul _ ha) hw
  intro R D
  rw [blade,blade,← monomial_basis,← monomial_basis,monomial,monomial,
    mul_assoc,← mul_assoc (word .anti _),word_comm .anti .hol,
    smul_mul_assoc,mul_smul_comm,mul_assoc (word .hol _),← mul_assoc,
    ← word_append,← word_append]
  exact type_smul _ (pure_mem _ _ _)

theorem density_top (hv : ofType n n v) : v = density n v • volume n := by
  refine type_induction (fun t ↦ t = density n t • volume n)
    ?_ (by simp) ?_ ?_ hv
  · intro J K
    rw [blade,← monomial_basis,full_monomial,map_smul,density_volume,smul_eq_mul,mul_one]
  · intro a b ha hb
    rw [map_add,add_smul,← ha,← hb]
  · intro z a ha
    rw [map_smul,smul_eq_mul,← smul_smul,← ha]

theorem hodge_wedge (hp : p ≤ n) (hq : q ≤ n) (hv : ofType p q v) (hw : ofType p q w) :
    hodge n v * barAlg n w = gram v w • volume n := by
  have he := product_type (hodge_type hv) (conjugate_type hw)
  rw [Nat.sub_add_cancel hq,Nat.sub_add_cancel hp] at he
  rw [density_top he,hodge_pair]

theorem excess (hv : ofType p q v) (h : ¬ (p ≤ n ∧ q ≤ n)) : v = 0 := by
  refine type_induction (fun t ↦ t = 0) ?_ rfl
    (fun _ _ ha hb ↦ by rw [ha,hb,add_zero]) (fun _ _ ha ↦ by rw [ha,smul_zero]) hv
  intro J K
  exact (h ⟨by simpa using Fintype.card_le_of_injective _ J.injective,
    by simpa using Fintype.card_le_of_injective _ K.injective⟩).elim

theorem star_wedge (hv : ofType p q v) (hw : ofType p q w) :
    hodge n v * barAlg n w = gram v w • volume n := by
  by_cases h : p ≤ n ∧ q ≤ n
  · exact hodge_wedge h.1 h.2 hv hw
  simp [excess hv h]

end ANNS.ChapterIII.Bidegree.FiberHodge
