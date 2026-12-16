module

public import ANNS.ChapterII.ParacompactRefinement
public import ANNS.ChapterII.FiniteTupleShrinking

/-! # ANNS II.3.116. A finite refinement subordinate to prescribed intersection covers (Stacks 09UW) -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII

universe u

open scoped Simplicial
open _root_.AlgebraicTopology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace OrderedCech

variable {X : TopCat.{u}} {ι κ τ : Type u}

namespace Comparison

open HomologicalComplex CategoryTheory.Abelian
attribute [local instance] has_ext
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000

variable {F G L : AbSheaf X} {U : ι → Opens X} {V : κ → Opens X} {n : ℕ}

theorem lemma_3_116 [CompactSpace X] [T2Space X] (hu : iSup U = ⊤)
    {Λ : (Fin (n+1) → ι) → Type u} [∀ t, Nonempty (Λ t)]
    (W : ∀ t, Λ t → Opens X) (hw : ∀ t, meet U t ≤ ⨆ i, W t i) :
    ∃ (J : Type u) (_ : Finite J) (V : J → Opens X) (_ : iSup V = ⊤) (r : Refinement U V),
      (∀ j, closure (V j : Set X) ⊆ (U (r.index j) : Set X)) ∧
      ∀ t : Fin (n+1) → J, ∃ l : Λ (r.index ∘ t), meet V t ≤ W (r.index ∘ t) l := by
  classical
  have ex (t : Fin (n+1) → ι) (x : X) (hx : x ∈ meet U t) :
      ∃ l, x ∈ W t l := Opens.mem_iSup.mp (hw t hx)
  choose i hi using ex
  obtain ⟨D,hd,r,he⟩ := simultaneous_refinement hu (fun t x hx ↦ W t (i t x hx)) hi
  have cv : (Set.univ : Set X) ⊆ ⋃ j, (D j : Set X) := fun x hx ↦
    Set.mem_iUnion.mpr (Opens.mem_iSup.mp (hd.ge (show x ∈ (⊤ : Opens X) from hx)))
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun j ↦ (D j : Set X))
    (fun j ↦ (D j).isOpen) cv

  have cv' : (Set.univ : Set X) ⊆ ⋃ j : s, (D j.val : Set X) := by
    intro x hx
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (hs hx)
    obtain ⟨h,he⟩ := Set.mem_iUnion.mp hj
    exact Set.mem_iUnion.mpr ⟨⟨j,h⟩,he⟩
  obtain ⟨P,hP,hc,hD⟩ := ShrinkingCovers.shrink_compact_cover isCompact_univ
    (fun j : s ↦ (D j.val : Set X)) (fun j ↦ (D j.val).isOpen) cv'
  let V : s → Opens X := fun j ↦ ⟨P j,hP j⟩
  have hv : iSup V = ⊤ := top_unique fun _ hx ↦
    Opens.mem_iSup.mpr (Set.mem_iUnion.mp (hc hx))
  have hd' (j : s) : V j ≤ D j.val := fun _ hx ↦ hD j (subset_closure hx)
  let a : Refinement U V := ⟨fun j ↦ r.index j.val,fun j ↦ (hd' j).trans (r.le j.val)⟩
  refine ⟨s,inferInstance,V,hv,a,fun j _ hx ↦ r.le _ (hD j hx),?_⟩
  intro t
  have e : meet V t ≤ meet D (Subtype.val ∘ t) := fun _ hx k ↦ hd' (t k) (hx k)
  by_cases h : (meet D (Subtype.val ∘ t) : Set X).Nonempty
  · obtain ⟨ht,hw'⟩ := he _ h
    exact ⟨i _ _ ht,e.trans hw'⟩
  · exact ⟨Classical.arbitrary _,fun x hx ↦ (h ⟨x,e hx⟩).elim⟩

end Comparison

end OrderedCech

end ANNS.ChapterII
