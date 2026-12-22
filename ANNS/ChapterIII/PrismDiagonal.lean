module

public import ANNS.ChapterIII.PrismTriangulation

/-! # Equality of two coordinates is a simplicial condition

In a monotone coupling two identically distributed coordinates agree
on every vertex carrying positive mass.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open Set Function Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations.Prism

variable {ι : Type} {X : Type} [TopologicalSpace X] {K : PreAbstractSimplicialComplex ι}


variable {J : Type} [LinearOrder ι] {s : Finset (J → ι)}
    {w : (J → ι) → ℝ} {i j : J}

theorem order_of_equal_marginals (hs : Sorted s) (hw : Carried w s)
    (he : marginal s w i = marginal s w j) {v : J → ι} (hv : v ∈ s) :
    v j ≤ v i := by
  by_contra! hn
  let B := projected s i ∪ projected s j
  have eq := (cut_sum s w i (v i) B Finset.subset_union_left).symm
  rw [he,cut_sum s w j (v i) B Finset.subset_union_right] at eq
  refine ne_of_lt (a := (∑ u ∈ s, if u j ≤ v i then w u else 0))
    (b := (∑ u ∈ s, if u i ≤ v i then w u else 0)) ?_ eq.symm
  apply Finset.sum_lt_sum
  · intro u hu
    by_cases h : u j ≤ v i
    · have he' : u ≤ v := (hs u hu v hv).resolve_right
        (fun k => hn.not_ge ((k j).trans h))
      rw [ite_eq_left h,ite_eq_left (he' i)]
    rw [ite_eq_right h]
    exact ite_nonneg (hw.1.1 u) le_rfl
  exact ⟨v,hv,by rw [ite_eq_right hn.not_ge,ite_eq_left le_rfl]; exact hw.2 _ hv⟩

theorem equal_marginals_iff (hs : Sorted s) (hw : Carried w s) :
    marginal s w i = marginal s w j ↔ ∀ v ∈ s, v i = v j := by
  constructor
  · intro he v hv
    exact le_antisymm (order_of_equal_marginals hs hw he.symm hv)
      (order_of_equal_marginals hs hw he hv)
  intro he
  funext a
  apply Finset.sum_congr rfl
  intro v hv
  rw [he v hv]

end ANNS.ChapterIII.Triangulations.Prism
