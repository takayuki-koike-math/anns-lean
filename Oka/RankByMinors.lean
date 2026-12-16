module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.Complex.Basic

/-! Rank by minors, allowing empty matrices and without choosing a fixed pivot set. -/

@[expose] public section
noncomputable section
open scoped Classical
namespace Oka.Grauert.LocalRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {I J : Type} [Fintype I] [Fintype J] (A : Matrix I J ℂ) {k : ℕ}


omit [Fintype I] in
theorem pick_columns (h : k ≤ A.rank) :
    ∃ u : Fin k → J, LinearIndependent ℂ (A.col ∘ u) := by
  obtain ⟨L,f,hf,hs,hi⟩ := exists_linearIndependent' ℂ A.col
  let _ := Fintype.ofInjective f hf
  have e : A.rank = Fintype.card L := by
    rw [← Matrix.finrank_span_range_col,← hs,finrank_span_eq_card hi]
  let u : Fin k ↪ L := (Fin.castLEEmb (h.trans_eq e)).trans (Fintype.equivFin L).symm.toEmbedding
  exact ⟨f ∘ u,hi.comp u u.injective⟩

theorem rank_by_minors :
    k ≤ A.rank ↔ ∃ (u : Fin k → I) (v : Fin k → J), (A.submatrix u v).det ≠ 0 := by
  constructor
  · intro h
    obtain ⟨v,hv⟩ := pick_columns A h
    let N := A.submatrix id v
    have hn : k ≤ N.transpose.rank := by
      rw [Matrix.rank_transpose,← Matrix.finrank_span_range_col]
      change k ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range (A.col ∘ v)))
      rw [finrank_span_eq_card hv,Fintype.card_fin]
    obtain ⟨u,hu⟩ := pick_columns N.transpose hn
    have e : LinearIndependent ℂ (A.submatrix u v).transpose.col := hu
    have hi := (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_col_iff_isUnit.mp e)
    rw [Matrix.det_transpose] at hi
    exact ⟨u,v,hi.ne_zero⟩
  · rintro ⟨u,v,he⟩
    have e := Matrix.rank_submatrix_le A u v
    rw [← Matrix.finrank_span_range_col,finrank_span_eq_card
      (Matrix.linearIndependent_cols_of_det_ne_zero he),Fintype.card_fin] at e
    exact e

end Oka.Grauert.LocalRank
