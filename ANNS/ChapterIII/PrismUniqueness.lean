module

public import ANNS.ChapterIII.PrismMarginal

/-! # A chain of tuples is determined by the weights of its projections

For a chain the mass below a tuple is the minimum of its coordinate
masses. Equality of all lower masses determines each atom by subtraction.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000

open Set Function Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations.Prism

variable {J : Type} {ι : J → Type} [∀ j, LinearOrder (ι j)]
    {s t : Finset (∀ j, ι j)} {w z : (∀ j, ι j) → ℝ}


def below (s : Finset (∀ j, ι j)) (w : (∀ j, ι j) → ℝ) (x : ∀ j, ι j) : ℝ :=
  ∑ v ∈ s, if v ≤ x then w v else 0

theorem below_subset (hs : s ⊆ t) (hz : ∀ v, v ∉ s → w v = 0) :
    below s w = below t w := by
  funext x
  apply Finset.sum_subset hs
  intro v _ hv
  simp [hz v hv]

theorem cut_minimum [Nonempty J] (hs : Sorted s) (x : ∀ j, ι j) :
    ∃ j, ∀ v ∈ s, v ≤ x ↔ v j ≤ x j := by
  by_cases hn : (s.filter fun v => ¬ v ≤ x).Nonempty
  · obtain ⟨u,hu,hm⟩ := Finset.exists_minimal hn
    obtain ⟨hu,he⟩ := Finset.mem_filter.mp hu
    obtain ⟨j,hj⟩ := not_forall.mp he
    refine ⟨j,fun v hv => ⟨fun h => h j,?_⟩⟩
    intro h
    by_contra hx
    have h' : u ≤ v := (hs v hv u hu).elim
      (hm (Finset.mem_filter.mpr ⟨hv,hx⟩)) id
    exact hj ((h' j).trans h)
  obtain ⟨j⟩ := ‹Nonempty J›
  exact ⟨j,fun v hv => ⟨fun h => h _,fun _ => by_contra fun h =>
    hn ⟨v,Finset.mem_filter.mpr ⟨hv,h⟩⟩⟩⟩

theorem below_le [Nonempty J] (ht : Sorted t) (hw : w ∈ closedFace s)
    (he : marginal s w = marginal t z) (x : ∀ j, ι j) :
    below s w x ≤ below t z x := by
  obtain ⟨j,hj⟩ := cut_minimum ht x
  let B := projected s j ∪ projected t j
  have hsum := (cut_sum s w j (x j) B Finset.subset_union_left).symm
  rw [he,cut_sum t z j (x j) B Finset.subset_union_right] at hsum
  unfold below
  apply le_trans _ (hsum.trans _).le
  · apply Finset.sum_le_sum
    intro v _
    by_cases h : v ≤ x
    · rw [ite_eq_left h,ite_eq_left (h j)]
    rw [ite_eq_right h]
    exact ite_nonneg (hw.1 v) le_rfl
  apply Finset.sum_congr rfl
  intro v hv
  by_cases h : v ≤ x
  · rw [ite_eq_left ((hj v hv).mp h),ite_eq_left h]
  rw [ite_eq_right (mt (hj v hv).mpr h),ite_eq_right h]

theorem below_injective (hw : ∀ v, v ∉ s → w v = 0)
    (hz : ∀ v, v ∉ s → z v = 0) (he : below s w = below s z) : w = z := by
  by_contra hn
  have h : (s.filter fun v => w v ≠ z v).Nonempty := by
    obtain ⟨x,hx⟩ := Function.ne_iff.mp hn
    have hx' : x ∈ s := by_contra fun h => hx ((hw x h).trans (hz x h).symm)
    exact ⟨x,Finset.mem_filter.mpr ⟨hx',hx⟩⟩
  obtain ⟨v,hv,hm⟩ := Finset.exists_minimal h
  obtain ⟨hv,hne⟩ := Finset.mem_filter.mp hv
  apply hne
  have h0 := congrFun he v
  unfold below at h0
  rw [← Finset.add_sum_erase _ _ hv,← Finset.add_sum_erase _ (fun u => if u ≤ v then z u else 0) hv,
    ite_eq_left le_rfl,ite_eq_left le_rfl] at h0
  have eq : (∑ u ∈ s.erase v, if u ≤ v then w u else 0) =
      ∑ u ∈ s.erase v, if u ≤ v then z u else 0 := by
    apply Finset.sum_congr rfl
    intro u hu
    obtain ⟨hne,hu⟩ := Finset.mem_erase.mp hu
    by_cases h : u ≤ v
    · rw [ite_eq_left h,ite_eq_left h]
      by_contra h'
      exact hne (le_antisymm h (hm (Finset.mem_filter.mpr ⟨hu,h'⟩) h))
    rw [ite_eq_right h,ite_eq_right h]
  exact add_right_cancel (h0.trans (congrArg (z v + ·) eq.symm))

theorem unique [Nonempty J] (hs : Sorted s) (ht : Sorted t)
    (hw : w ∈ closedFace s) (hz : z ∈ closedFace t)
    (he : marginal s w = marginal t z) : w = z := by
  have h : below s w = below t z := funext fun x =>
    le_antisymm (below_le ht hw he x) (below_le hs hz he.symm x)
  rw [below_subset (t := s ∪ t) Finset.subset_union_left hw.2.1,
    below_subset (t := s ∪ t) Finset.subset_union_right hz.2.1] at h
  exact below_injective
    (fun x hx => hw.2.1 _ (fun h => hx (Finset.mem_union_left _ h)))
    (fun x hx => hz.2.1 _ (fun h => hx (Finset.mem_union_right _ h))) h

end ANNS.ChapterIII.Triangulations.Prism
