module

public import ANNS.ChapterIII.HomologySmallUnion

/-! # Nested-open criterion in the singular subcomplex model -/

@[expose] public section
noncomputable section

set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open Set Filter Function Metric Topology TopologicalSpace
open scoped Classical Topology
namespace ANNS.ChapterIII.FiniteHomology

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open ANNS.AlgebraicTopology MayerVietoris SmallSingular
open scoped Simplicial

variable {X : Type} [TopologicalSpace X] {U V W : Set X}

def Image (U V : Set X) (q : ℕ) : Prop :=
  ∃ h : U ⊆ V, FiniteImage (induced (inSubset_mono X h) q)

variable {q : ℕ}

theorem Image.left (h : Image V W q) (i : U ⊆ V) : Image U W q := by
  obtain ⟨j,hj⟩ := h
  refine ⟨i.trans j,?_⟩
  have he := FiniteImage.pre (induced (inSubset_mono X i) q) hj
  rw [induced_comp] at he
  exact he

theorem Image.right (h : Image U V q) (i : V ⊆ W) : Image U W q := by
  obtain ⟨j,hj⟩ := h
  refine ⟨j.trans i,?_⟩
  have he := FiniteImage.post hj (induced (inSubset_mono X i) q)
  rw [induced_comp] at he
  exact he

theorem Image.empty (V : Set X) (q : ℕ) : Image ∅ V q := by
  refine ⟨empty_subset _,?_⟩
  have := along (localIso X ∅ q).symm (FiniteHomology.empty (∅ : Set X) q)
  exact FiniteImage.of_source _

theorem Image.union {U' V' : Set X} (a : U ⊆ U') (b : V ⊆ V')
    (hu : IsOpen U) (hv : IsOpen V) (ha : Image U' W q) (hb : Image V' W q)
    (hi : ∀ n,q = n+1 → Image (U ∩ V) (U' ∩ V') n) :
    Image (U ∪ V) W q := by
  obtain ⟨hu',hu''⟩ := ha
  obtain ⟨hv',hv''⟩ := hb
  have h : U ∪ V ⊆ W := union_subset (a.trans hu') (b.trans hv')
  refine ⟨h,?_⟩
  have := up_epi hu hv q
  apply FiniteImage.of_epi (f:=induced (up U V) q)
  rw [induced_comp]
  let c := sup_le (inSubset_mono X hu') (inSubset_mono X hv')
  apply nested_union (inSubset_mono X a) (inSubset_mono X b) c q hu'' hv''
  intro n hn
  obtain ⟨_,hk⟩ := hi n hn
  have he : ∀ (C D : (singular X).Subcomplex),C = inSubset X (U ∩ V) →
      D = inSubset X (U' ∩ V') → ∀ i : C ≤ D,FiniteImage (induced i n) := by
    rintro _ _ rfl rfl _
    exact hk
  exact he _ _ (inSubset_inter X _ _).symm (inSubset_inter X _ _).symm _

end ANNS.ChapterIII.FiniteHomology
