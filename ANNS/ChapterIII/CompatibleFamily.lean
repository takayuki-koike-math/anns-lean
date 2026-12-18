module

public import ANNS.ChapterIII.NestedCells

/-! # ANNS III.2.55. A common CW decomposition and the induced triangulation of a closed subset -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Set Filter Topology
namespace ANNS.ChapterIII.Triangulations

open SimplicialStars SimplicialStars.Cells Topology.RelCWComplex
open scoped Classical

variable {X : Type} [TopologicalSpace X]

variable [CWComplex (univ : Set X)] [T2Space X] {m : ℕ}

open ChapterII.FaceNeighborhood

def Compatible (T : Structure X) (A : Set X) (B : Fin m → Set X) : Prop :=
  ∃ Z : CWComplex.Subcomplex (univ : Set X), (Z : Set X) = A ∧
    (IsCompact A → CWComplex.Finite (Z : Set X)) ∧
    (∀ j, ∃ W : CWComplex.Subcomplex (univ : Set X), (W : Set X) = B j) ∧
    (∀ j, ∃ W : CWComplex.Subcomplex (Z : Set X), (W : Set X) = B j) ∧
    IsSubcomplex T.triangulation A ∧ (∀ j, IsSubcomplex T.triangulation (B j)) ∧
    ∃ S : Triangulation A (Nodes X),
      (∀ x : A, (S.homeomorph x).val = (T.triangulation.homeomorph x.val).val) ∧
      ∀ j, IsSubcomplex S ((Subtype.val : A → X) ⁻¹' B j)

theorem compatible (T : Structure X) {A : Set X} {B : Fin m → Set X}
    (ha : IsClosed A) (hc : Adapted A)
    (hb : ∀ j, IsClosed (B j)) (hd : ∀ j, Adapted (B j)) (he : ∀ j, B j ⊆ A) :
    Compatible T A B :=
  ⟨selected ha hc,rfl,finite_selected T ha hc,fun j ↦ ⟨selected (hb j) (hd j),rfl⟩,
    fun j ↦ ⟨nested ha hc (hb j) (hd j) (he j),rfl⟩,
    as_faces T ha hc,fun j ↦ as_faces T (hb j) (hd j),
    induced T ha hc,fun _ ↦ rfl,fun j ↦ inside T ha hc (hb j) (hd j) (he j)⟩

theorem triangulable {T : Structure X} {A : Set X} {B : Fin m → Set X}
    (h : Compatible T A B) : Triangulable A := by
  obtain ⟨_,_,_,_,_,_,_,S,_⟩ := h
  exact ⟨_,⟨S⟩⟩

end ANNS.ChapterIII.Triangulations
