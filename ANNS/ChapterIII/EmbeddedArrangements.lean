module

public import ANNS.ChapterIII.AffineDomains
public import ANNS.ChapterIII.SimplicialComplement

/-! # III.2.55 for an ambient space modelled on a closed part of an arrangement

The image need only be closed in the chosen open domain. In particular the
ambient space may itself be a singular union of flats of different dimensions.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open Set Function Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations

open CWBridge

variable {ι X Y J : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]

/-- Restriction to a closed union of open faces, preserving barycentric coordinates. -/
theorem OnFaces.induce_embedding {T : Triangulation Y ι} {e : X → Y}
    (h : OnFaces T (range e)) (he : IsEmbedding e) :
    ∃ U : Triangulation X ι, U.complex.faces ⊆ T.complex.faces ∧
      ∀ x, (U.homeomorph x).val = (T.homeomorph (e x)).val := by
  let L : PreAbstractSimplicialComplex ι :=
    { faces := {s | s ∈ T.complex.faces ∧ patch T s ⊆ range e}
      isRelLowerSet_faces := by
        rintro s ⟨hs,hp⟩
        exact ⟨(T.complex.isRelLowerSet_faces hs).1,fun _ ht hn =>
          ⟨(T.complex.isRelLowerSet_faces hs).2 ht hn,fun _ hx => hp (closedFace_mono ht hx)⟩⟩ }
  have hl : L.faces ⊆ T.complex.faces := fun _ hs => hs.1
  have hm (y : Y) : y ∈ range e ↔ (T.homeomorph y).val ∈ realization L := by
    constructor
    · intro hy
      obtain ⟨s,hs,hc⟩ := exists_face (T.homeomorph y).property
      exact ⟨s,⟨hs,h.patch_subset hc hy⟩,hc.1⟩
    rintro ⟨s,hs,hc⟩
    exact hs.2 hc
  exact ⟨along he.toHomeomorph (restricted T hl hm),hl,fun _ => rfl⟩

theorem OnFaces.embedded_cells {T : Triangulation Y ι} {e : X → Y}
    (h : OnFaces T (range e)) (he : IsEmbedding e) :
    ∃ U : Triangulation X ι, ∀ {x y}, Shared U x y → Shared T (e x) (e y) := by
  obtain ⟨U,_,hu⟩ := h.induce_embedding he
  refine ⟨U,?_⟩
  rintro x y ⟨s,hx,hy⟩
  rw [hu] at hx hy
  exact ⟨s,hx,hy⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : J → Set E} {V : Set E} {e : X → V}

/-- One triangulation works for every relatively closed incidence condition. -/
theorem embedded_flat_cells (hv : IsOpen V) (he : IsClosedEmbedding e)
    (hf : ∀ j, Flat (F j)) (hl : LocallyFinite F)
    (hr : Detected F Subtype.val (range e)) :
    ∃ κ : Type, ∃ U : Triangulation X κ, ∀ S, IsClosed S →
      Detected F (Subtype.val ∘ e) S → OnFaces U S := by
  obtain ⟨κ,T,ht⟩ := flat_cells hv.isOpenEmbedding_subtypeVal hf hl
  obtain ⟨U,hu⟩ := (ht _ he.isClosed_range hr).embedded_cells he.isEmbedding
  refine ⟨κ,U,fun _ hs hd => ⟨hs,fun {x y} h => hd ?_⟩⟩
  intro i
  have hi := ht _ ((hf i).closed.preimage continuous_subtypeVal) (Detected.test i)
  exact ⟨hi.shared (hu h),hi.shared (hu h.symm)⟩

open ComplexGeometry.AnalyticGeometry

theorem embedded_flat_family {m : ℕ} {A : Set X} {B : Fin m → Set X}
    (hv : IsOpen V) (he : IsClosedEmbedding e) (hf : ∀ j, Flat (F j))
    (hl : LocallyFinite F) (hr : Detected F Subtype.val (range e))
    (ha : IsClosed A) (da : Detected F (Subtype.val ∘ e) A)
    (hb : ∀ j, IsClosed (B j)) (db : ∀ j, Detected F (Subtype.val ∘ e) (B j))
    (hs : ∀ j, B j ⊆ A) : Triangulates A B := by
  let := he.isEmbedding.t2Space
  obtain ⟨_,U,hu⟩ := embedded_flat_cells hv he hf hl hr
  exact (hu _ ha da).triangulates (fun j => hu _ (hb j) (db j)) hs

end ANNS.ChapterIII.Triangulations

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open ANNS.ChapterII.Ringed Triangulations

/-- III.2.55 with the original analytic subsets on the vanishing space. -/
theorem theorem_2_55_embedded_arrangement {R : LocRingSpC} {m : ℕ} {A : Set R.space}
    {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {V : Set E} {F : J → Set E} {e : R.space → V}
    (h : IsComplexSpace R) (hv : IsOpen V) (he : IsClosedEmbedding e)
    (hf : ∀ j, Flat (F j)) (hl : LocallyFinite F) (hr : Detected F Subtype.val (range e))
    (ha : AnalyticSubset R A) {B : Fin m → Set (vanishing R A).base}
    (hb : ∀ j, AnalyticSubset (vanishing R A).object (B j))
    (da : Detected F (Subtype.val ∘ e) A)
    (db : ∀ j, Detected F (Subtype.val ∘ e) ((vanishing R A).j '' B j)) :
    Triangulates A (fun j => (vanishing R A).j '' B j) := by
  refine embedded_flat_family hv he hf hl hr (analytic_closed ha) da
    (fun j => analytic_closed (IdealComparison.image_analytic _ (B j)
      (finite_vanishing h ha) (hb j))) db ?_
  rintro j _ ⟨y,_,rfl⟩
  exact (support_vanishing ha).le y.property

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
