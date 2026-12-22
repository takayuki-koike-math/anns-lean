module

public import ANNS.ChapterIII.CupLocalParameters
import Mathlib.Analysis.Convex.Topology

/-! # Open sets on which each simplex either covers the set or misses it -/

@[expose] public section

open Set ANNS.SimplexCurrents
open scoped Classical

namespace ANNS.ChapterIII.IntersectionCup.TopParameters

variable {M : Type*} [TopologicalSpace M] {p : ℕ}

/-- Continuity only on the simplex suffices. -/
theorem image_subset_closure_interior {s : ModelSpace p → M}
    (hs : ContinuousOn s (simplex p)) :
    s '' simplex p ⊆ closure (s '' interior (simplex p)) := by
  rintro _ ⟨x,hx,rfl⟩
  apply ((hs x hx).mono interior_subset).mem_closure_image
  rw [(simplex_convex p).closure_interior_eq_closure_of_nonempty_interior
    (GeometricIteration.simplex_inside p)]
  exact subset_closure hx

variable {T : Type*} [Finite T] (s : T → ModelSpace p → M)
  (hc : ∀ i, ContinuousOn (s i) (simplex p))
  (ho : ∀ i, IsOpen (s i '' interior (simplex p)))

include hc ho

/-- A nonempty open test region can be shrunk simultaneously for all simplices. -/
theorem exists_open_dichotomy {V : Set M} (hv : IsOpen V) (hn : V.Nonempty) :
    ∃ U : Set M, IsOpen U ∧ U.Nonempty ∧ U ⊆ V ∧
      ∀ i, U ⊆ s i '' interior (simplex p) ∨ Disjoint U (s i '' simplex p) := by
  let _ := Fintype.ofFinite T
  suffices h : ∀ t : Finset T, ∃ U : Set M, IsOpen U ∧ U.Nonempty ∧ U ⊆ V ∧
      ∀ i ∈ t, U ⊆ s i '' interior (simplex p) ∨ Disjoint U (s i '' simplex p) by
    simpa only [Finset.mem_univ, true_implies] using h Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty => exact ⟨V,hv,hn,Subset.rfl,by simp⟩
  | @insert i t _ ih =>
    obtain ⟨U,hu,he,hsub,hd⟩ := ih
    by_cases h : Disjoint U (s i '' simplex p)
    · refine ⟨U,hu,he,hsub,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact Or.inr h
      · exact hd j hj
    obtain ⟨x,hx,hx'⟩ := Set.not_disjoint_iff.mp h
    have hi := mem_closure_iff.mp (image_subset_closure_interior (hc i) hx') _ hu hx
    refine ⟨U ∩ s i '' interior (simplex p),hu.inter (ho i),hi,
      inter_subset_left.trans hsub,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact Or.inl inter_subset_right
    exact (hd j hj).imp (inter_subset_left.trans ·) (·.mono_left inter_subset_left)

/-- A dense open set with a locally fixed choice for every simplex. -/
theorem exists_dense_open_dichotomy :
    ∃ D : Set M, IsOpen D ∧ Dense D ∧
      ∀ x ∈ D, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ U ⊆ D ∧
        ∀ i, U ⊆ s i '' interior (simplex p) ∨ Disjoint U (s i '' simplex p) := by
  let D := {x | ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
    ∀ i, U ⊆ s i '' interior (simplex p) ∨ Disjoint U (s i '' simplex p)}
  refine ⟨D,?_,?_,?_⟩
  · apply isOpen_iff_forall_mem_open.mpr
    rintro x ⟨U,hu,hx,hd⟩
    exact ⟨U,fun y hy => ⟨U,hu,hy,hd⟩,hu,hx⟩
  · apply dense_iff_inter_open.mpr
    intro V hv hn
    obtain ⟨U,hu,⟨x,hx⟩,hsub,hd⟩ := exists_open_dichotomy s hc ho hv hn
    exact ⟨x,hsub hx,⟨U,hu,hx,hd⟩⟩
  · rintro x ⟨U,hu,hx,hd⟩
    exact ⟨U,hu,hx,fun y hy => ⟨U,hu,hy,hd⟩,hd⟩

/-- The pointwise dichotomy on an ambient dense open set. -/
theorem exists_dense_open_interior_or_avoid :
    ∃ D : Set M, IsOpen D ∧ Dense D ∧
      ∀ x ∈ D, ∀ i, x ∈ s i '' interior (simplex p) ∨ x ∉ s i '' simplex p := by
  obtain ⟨D,hd,he,hl⟩ := exists_dense_open_dichotomy s hc ho
  refine ⟨D,hd,he,?_⟩
  intro x hx i
  obtain ⟨U,_,hu,_,h⟩ := hl x hx
  exact (h i).imp (· hu) (fun d => Set.disjoint_left.mp d hu)

/-- The good points inside the union are dense in that union, even when the
simplices do not cover the ambient space. -/
theorem exists_dense_in_union :
    ∃ D : Set M, IsOpen D ∧ D ⊆ (⋃ i, s i '' interior (simplex p)) ∧
      (⋃ i, s i '' simplex p) ⊆ closure D ∧
      ∀ x ∈ D, ∀ i, x ∈ s i '' interior (simplex p) ∨ x ∉ s i '' simplex p := by
  obtain ⟨E,he,hd,hl⟩ := exists_dense_open_interior_or_avoid s hc ho
  refine ⟨E ∩ ⋃ i, s i '' interior (simplex p),he.inter (isOpen_iUnion ho),
    inter_subset_right,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    apply mem_closure_iff.mpr
    intro V hv hx'
    have h := mem_closure_iff.mp (image_subset_closure_interior (hc i) hi) V hv hx'
    obtain ⟨y,⟨hv',hi'⟩,hy⟩ := hd.inter_open_nonempty _ (hv.inter (ho i)) h
    exact ⟨y,hv',hy,mem_iUnion.mpr ⟨i,hi'⟩⟩
  · exact fun x hx => hl x hx.1

end ANNS.ChapterIII.IntersectionCup.TopParameters
