module

public import ANNS.ChapterIII.CoordinateTests

/-! # Finite products, including the empty product, and transport to models -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open Set Function Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations

variable {ι : Type} {X : Type} [TopologicalSpace X] {K : PreAbstractSimplicialComplex ι}


open ComplexGeometry.AnalyticGeometry

variable {J L : Type} {Y : Type} [TopologicalSpace Y] {A : L → Set X}

theorem singleton_space (X : Type) [TopologicalSpace X] [Subsingleton X] [T2Space X] :
    Triangulable X := by
  let b := barycenter ({()} : Finset Unit)
  have hb : b ∈ closedFace ({()} : Finset Unit) := barycenter_mem _ (Finset.singleton_nonempty _)
  have he : range (fun _ : Unit => b) = closedFace ({()} : Finset Unit) := by
    ext w
    exact ⟨by rintro ⟨_,rfl⟩; exact hb,fun h => ⟨(),single_unique hb h⟩⟩
  obtain ⟨U,_⟩ := PanelGluing.assemble (D := fun _ : X => Unit) (fun _ => {()})
    (fun _ _ => b) (fun _ => continuous_const) (fun _ => he)
    (fun x _ => x) (fun _ => continuous_const) (locallyFinite_of_finite _)
    (fun x => ⟨x,(),rfl⟩) (fun _ _ _ _ => ⟨fun _ => rfl, fun _ => Subsingleton.elim _ _⟩)
  exact ⟨_,⟨U⟩⟩

theorem triangulable_pi [Finite J] {X : J → Type}
    [∀ j, TopologicalSpace (X j)] [∀ j, T2Space (X j)]
    (h : ∀ j, Triangulable (X j)) : Triangulable (∀ j, X j) := by
  cases isEmpty_or_nonempty J with
  | inl h => exact singleton_space _
  | inr e => exact finite_product h

theorem coordinate_cells (J : Type) [Finite J] [T2Space X]
    {T : Triangulation X ι} (ha : ∀ l, OnFaces T (A l)) :
    ∃ κ : Type, ∃ U : Triangulation (J → X) κ,
      ∀ B, CoordinateLocus A B → OnFaces U B := by
  cases isEmpty_or_nonempty J with
  | inr h =>
    obtain ⟨U,hu⟩ := coordinate_triangulation J ha
    exact ⟨_,U,hu⟩
  | inl h =>
    obtain ⟨κ,⟨U⟩⟩ := singleton_space (J → X)
    exact ⟨κ,U,fun B hb => ⟨hb.closed,fun {x y} _ hx => (Subsingleton.elim x y) ▸ hx⟩⟩

def along (e : Y ≃ₜ X) (T : Triangulation X ι) : Triangulation Y ι :=
  ⟨T.complex,e.trans T.homeomorph,T.locallyFinite⟩

theorem OnFaces.preimage {T : Triangulation X ι} {S : Set X} (hs : OnFaces T S)
    (e : Y ≃ₜ X) : OnFaces (along e T) (e ⁻¹' S) :=
  ⟨hs.closed.preimage e.continuous,fun h => hs.shared h⟩

theorem OnFaces.image {T : Triangulation X ι} {S : Set X} (hs : OnFaces T S)
    (e : X ≃ₜ Y) : OnFaces (along e.symm T) (e '' S) := by
  rw [e.image_eq_preimage_symm]
  exact hs.preimage _

theorem triangulates_on_power [T2Space X] [T2Space Y] [Finite J]
    (e : Y ≃ₜ (J → X)) {T : Triangulation X ι} (ha : ∀ l, OnFaces T (A l))
    {S : Set Y} {m : ℕ} {Z : Fin m → Set Y}
    (hs : CoordinateLocus A (e '' S)) (hz : ∀ j, CoordinateLocus A (e '' Z j))
    (he : ∀ j, Z j ⊆ S) : Triangulates S Z := by
  obtain ⟨κ,U,hu⟩ := coordinate_cells J ha
  have h {B : Set Y} (hb : CoordinateLocus A (e '' B)) :
      OnFaces (along e U) B := by
    simpa only [e.injective.preimage_image] using (hu _ hb).preimage e
  exact (h hs).triangulates (fun j => h (hz j)) he

end ANNS.ChapterIII.Triangulations
