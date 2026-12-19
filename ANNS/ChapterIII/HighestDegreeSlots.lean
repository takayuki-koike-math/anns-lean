module

public import ANNS.ChapterIII.TopNormComparison
public import ANNS.ChapterIII.InsertionSigns

/-! # ANNS III.2.110. Antiholomorphic contraction and saturation of the holomorphic degree -/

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

theorem ca_type (i : Fin n) (hv : ofType p (q+1) v) :
    ofType p q (ca i v) := by
  refine type_induction (fun w ↦ ofType p q (ca i w)) ?_
    (by rw [map_zero]; exact type_zero) ?_ ?_ hv
  · intro J K
    rw [blade,← monomial_basis,indexed,ca_through,ca_letters,Finset.mul_sum]
    apply type_smul
    apply Finset.sum_induction _ _ (fun a b ha hb ↦ type_add ha hb) type_zero
    intro s _
    split_ifs
    · rw [mul_smul_comm,deleted]
      exact type_smul _ (pure_mem _ _ _)
    · rw [mul_zero]
      exact type_zero
  · intro x y hx hy
    rw [map_add]
    exact type_add hx hy
  intro c x hx
  rw [map_smul]
  exact type_smul c hx

theorem eh_top (i : Fin n) (hv : ofType n q v) : eh i v = 0 := by
  refine type_induction (fun w ↦ eh i w = 0) ?_ (map_zero _) ?_ ?_ hv
  · intro J K
    apply repeated
    have he : leftIndices (code J K) = Finset.univ := by
      rw [left_code]
      apply Finset.eq_univ_of_card
      rw [Fintype.card_fin]
      exact (ofFinEmbEquiv J).property
    exact (Finset.mem_filter.mp (show i ∈ leftIndices (code J K) by rw [he]; simp)).2
  · intro x y hx hy
    rw [map_add,hx,hy,add_zero]
  intro c x hx
  rw [map_smul,hx,smul_zero]

theorem eh_ea (i j : Fin n) (v : Alg n) : eh i (ea j v) = -ea j (eh i v) := by
  rw [eh_mul,ea_mul,ea_mul,eh_mul,← mul_assoc,← mul_assoc,
    show basisGen .hol i * basisGen .anti j = -(basisGen .anti j * basisGen .hol i)
      from eq_neg_of_add_eq_zero_left (gen_swap .hol .anti (e i) (e j)),neg_mul]

end ANNS.ChapterIII.Bidegree.FiberHodge
