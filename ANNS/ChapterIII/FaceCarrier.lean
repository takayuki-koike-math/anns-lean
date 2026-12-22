module

public import ANNS.Riemann.FiniteGluing

/-! # The unique minimal face of a barycentric point

We allow infinitely many vertex labels. Only the support of a given point
is finite. In particular, these lemmas do not assume local finiteness.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open Set Function Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations

variable {ι : Type} {X : Type} [TopologicalSpace X] {K : PreAbstractSimplicialComplex ι}


/-- Coordinates positive precisely on the face `s`. -/
def Carried (x : ι → ℝ) (s : Finset ι) : Prop :=
  x ∈ closedFace s ∧ ∀ i ∈ s, 0 < x i

variable {x : ι → ℝ} {s t : Finset ι}

theorem Carried.nonempty (h : Carried x s) : s.Nonempty := by
  obtain rfl | hn := s.eq_empty_or_nonempty
  · have := h.1.2.2
    simp at this
  · exact hn

theorem Carried.mono (h : Carried x s) (ht : x ∈ closedFace t) : s ⊆ t := by
  intro i hi
  by_contra he
  exact (h.2 i hi).ne' (ht.2.1 i he)

theorem Carried.unique (hs : Carried x s) (ht : Carried x t) : s = t :=
  Finset.Subset.antisymm (hs.mono ht.1) (ht.mono hs.1)

theorem Carried.mem (h : Carried x s) (hx : x ∈ realization K) : s ∈ K.faces := by
  obtain ⟨t,ht,he⟩ := hx
  exact (K.isRelLowerSet_faces ht).2 (h.mono he) h.nonempty

theorem carrier_exists (hx : x ∈ closedFace s) : ∃ t, t ⊆ s ∧ Carried x t := by
  let t := s.filter fun i => 0 < x i
  have hz (i : ι) (hi : i ∉ t) : x i = 0 := by
    by_cases h : i ∈ s
    · exact le_antisymm (not_lt.mp fun hp => hi (Finset.mem_filter.mpr ⟨h,hp⟩)) (hx.1 i)
    · exact hx.2.1 _ h
  have hs : t ⊆ s := Finset.filter_subset _ _
  exact ⟨t,hs,⟨hx.1,hz,(Finset.sum_subset hs (fun i _ => hz i)).trans hx.2.2⟩,
    fun i hi => (Finset.mem_filter.mp hi).2⟩

theorem exists_face (hx : x ∈ realization K) : ∃ t ∈ K.faces, Carried x t := by
  obtain ⟨s,hs,hx⟩ := hx
  obtain ⟨t,ht,h⟩ := carrier_exists hx
  exact ⟨t,(K.isRelLowerSet_faces hs).2 ht h.nonempty,h⟩

theorem Carried.single {i : ι} (h : x ∈ closedFace {i}) : Carried x {i} := by
  obtain ⟨s,hs,hh⟩ := carrier_exists h
  exact (Finset.eq_singleton_iff_unique_mem.mpr
    ⟨by obtain ⟨j,hj⟩ := hh.nonempty; rwa [← Finset.mem_singleton.mp (hs hj)],
    fun j hj => Finset.mem_singleton.mp (hs hj)⟩ : s = {i}) ▸ hh

theorem single_unique {x y : ι → ℝ} {i : ι} (hx : x ∈ closedFace {i})
    (hy : y ∈ closedFace {i}) : x = y := by
  funext j
  by_cases h : j = i
  · subst j
    simpa using hx.2.2.trans hy.2.2.symm
  · exact (hx.2.1 j (by simpa)).trans (hy.2.1 j (by simpa)).symm

end ANNS.ChapterIII.Triangulations
