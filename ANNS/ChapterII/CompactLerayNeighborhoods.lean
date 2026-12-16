module

public import ANNS.ChapterII.CompactTrace
public import ANNS.ChapterII.FiniteTupleShrinking

/-! # ANNS II.3.111 and II.3.118. Finite Leray covers along a compact subset -/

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

namespace Along

variable {F : AbSheaf X} {Z : Set X}

/-- Restrict to the union of the ambient open family. -/
def OnUnion (F : AbSheaf X) (U : ι → Opens X) : Prop :=
  Leray (Trace.inv (iSup U : Opens X) F) (Trace.tr (X := X) (iSup U : Opens X) ∘ U)

/-- The neighborhood in the conclusion is the union of the finite family.
This allows the empty family if the compact set is empty. -/
def definition_3_111 (Z : Set X) (F : AbSheaf X) : Prop :=
  ∀ {ι : Type u} [Finite ι] (B : ι → Opens X), Z ⊆ (iSup B : Opens X) →
    ∃ (J : Type u) (_ : Finite J) (U : J → Opens X),
      Z ⊆ (iSup U : Opens X) ∧ Nonempty (Refinement B U) ∧ OnUnion F U

structure Stage (Z : Set X) (F : AbSheaf X) where
  index : Type u
  finite : Finite index
  family : index → Opens X
  covers : Z ⊆ (iSup family : Opens X)
  leray : OnUnion F family

abbrev Stage.area (P : Stage Z F) := iSup P.family

def Smaller (Q P : Stage Z F) : Prop :=
  IsCompact (closure (Q.area : Set X)) ∧ closure (Q.area : Set X) ⊆ (P.area : Set X) ∧
  ∃ r : Refinement P.family Q.family, ∀ j,
    IsCompact (closure (Q.family j : Set X)) ∧
      closure (Q.family j : Set X) ⊆ (P.family (r.index j) : Set X)

theorem start (h : definition_3_111 Z F) : Nonempty (Stage Z F) := by
  let B : PUnit.{u+1} → Opens X := fun _ ↦ ⊤
  obtain ⟨J,f,U,hU,_,hl⟩ := h B (fun _ _ ↦ Opens.mem_iSup.mpr ⟨PUnit.unit,trivial⟩)
  exact ⟨⟨J,f,U,hU,hl⟩⟩

theorem smaller_stage [T2Space X] [LocallyCompactSpace X] (hZ : IsCompact Z)
    (h : definition_3_111 Z F) (P : Stage Z F) (V : Opens X) (hV : Z ⊆ (V : Set X)) :
    ∃ Q : Stage Z F, Smaller Q P ∧ Q.area ≤ V := by
  have := P.finite
  obtain ⟨K,hk,hi,hs⟩ := exists_compact_between hZ (P.area.isOpen.inter V.isOpen)
    (Set.subset_inter P.covers hV)
  have hc : Z ⊆ ⋃ j, (P.family j : Set X) := fun _ hx ↦
    Set.mem_iUnion.mpr (Opens.mem_iSup.mp (P.covers hx))
  obtain ⟨W,ho,hw,ht⟩ := ShrinkingCovers.shrink_compact_cover hZ
    (fun j ↦ (P.family j : Set X)) (fun j ↦ (P.family j).isOpen) hc
  let B : P.index → Opens X := fun j ↦ ⟨W j ∩ interior K,(ho j).inter isOpen_interior⟩
  have hb : Z ⊆ (iSup B : Opens X) := by
    intro x hx
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (hw hx)
    exact Opens.mem_iSup.mpr ⟨j,hj,hi hx⟩

  obtain ⟨J,f,U,hu,⟨r⟩,hl⟩ := h B hb
  have hUK : ((iSup U : Opens X) : Set X) ⊆ K := by
    intro x hx
    obtain ⟨j,hj⟩ := Opens.mem_iSup.mp hx
    exact interior_subset (r.le j hj).2
  have hUK' := closure_minimal hUK hk.isClosed
  have hUW (j : J) : closure (U j : Set X) ⊆ closure (W (r.index j)) :=
    closure_mono (fun _ hx ↦ (r.le j hx).1)
  let s : Refinement P.family U :=
    ⟨r.index,fun j _ hx ↦ ht _ (hUW j (subset_closure hx))⟩
  refine ⟨⟨J,f,U,hu,hl⟩,⟨hk.of_isClosed_subset isClosed_closure hUK',
    fun _ hx ↦ (hs (hUK' hx)).1,s,?_⟩,fun _ hx ↦ (hs (hUK hx)).2⟩
  intro j
  have e : (U j : Set X) ⊆ K := fun _ hx ↦ interior_subset (r.le j hx).2
  exact ⟨hk.of_isClosed_subset isClosed_closure (closure_minimal e hk.isClosed),
    (hUW j).trans (ht _)⟩

end Along

end Comparison

end OrderedCech

end ANNS.ChapterII
