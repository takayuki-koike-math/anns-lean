module

public import ANNS.ChapterIII.SimplicialComplement

/-! # Relative arrangements in the complement of a coordinate locus -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open Set Function Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations

variable {ι : Type} {X : Type} [TopologicalSpace X] {K : PreAbstractSimplicialComplex ι}


open TopologicalSpace ComplexGeometry.AnalyticGeometry

variable {J L : Type} {F : L → Set X} {V : Opens (J → X)} {B : Set V}

/-- A closed set whose membership is determined on the domain by
coordinate equalities and the indicated closed conditions. -/
structure RelativeTests (F : L → Set X) (V : Opens (J → X)) (B : Set V) : Prop where
  closed : IsClosed B
  tests : ∀ {x y : V}, (∀ i j, x.val i = x.val j ↔ y.val i = y.val j) →
    (∀ i l, x.val i ∈ F l ↔ y.val i ∈ F l) → x ∈ B → y ∈ B

def adjoinBoundary (V : Opens (J → X)) (B : Set V) : Set (J → X) :=
  (Subtype.val '' Bᶜ)ᶜ

theorem boundary_test {x : J → X} (hx : x ∈ V) :
    x ∈ adjoinBoundary V B ↔ (⟨x,hx⟩ : V) ∈ B := by
  change (⟨x,hx⟩ : V) ∈ Subtype.val ⁻¹' (Subtype.val '' Bᶜ)ᶜ ↔ _
  rw [preimage_compl,Subtype.val_injective.preimage_image,compl_compl]

theorem boundary_ext {x : J → X} (hx : x ∉ V) : x ∈ adjoinBoundary V B := by
  rintro ⟨y,_,rfl⟩
  exact hx y.property

theorem RelativeTests.adjoin (h : RelativeTests F V B)
    (hv : CoordinateLocus F (V : Set (J → X))ᶜ) : CoordinateLocus F (adjoinBoundary V B) := by
  refine ⟨(V.isOpen.isOpenMap_subtypeVal _ h.closed.isOpen_compl).isClosed_compl,?_⟩
  intro x y hd hf hx
  by_cases hy : y ∈ V
  · have hxv : x ∈ V := by_contra fun hn => hv.tests (x := x) (y := y) hd hf hn hy
    exact (boundary_test hy).mpr (h.tests hd hf ((boundary_test hxv).mp hx))
  exact boundary_ext hy

theorem CoordinateLocus.trace {Z : Set (J → X)} (h : CoordinateLocus F Z)
    (V : Opens (J → X)) : RelativeTests F V (Subtype.val ⁻¹' Z) :=
  ⟨h.closed.preimage continuous_subtypeVal,fun hd hf => h.tests hd hf⟩

theorem relative_cells [Finite J] [T2Space X]
    {T : Triangulation X ι} (ha : ∀ l, OnFaces T (F l))
    (hv : CoordinateLocus F (V : Set (J → X))ᶜ) :
    ∃ κ : Type, ∃ U : Triangulation V κ, ∀ B, RelativeTests F V B → OnFaces U B := by
  obtain ⟨_,W,hw⟩ := coordinate_cells J ha
  obtain ⟨U,hu⟩ := (hw _ hv).restrict
  let e := Homeomorph.setCongr (compl_compl (V : Set (J → X))).symm
  refine ⟨_,along e U,?_⟩
  intro B hb
  have h := (hu _ (hw _ (hb.adjoin hv))).preimage e
  have he : e ⁻¹' (Subtype.val ⁻¹' adjoinBoundary V B) = B := by
    ext x
    exact boundary_test x.property
  rw [he] at h
  exact h

theorem ordered_configurations (J : Type) [Finite J] [T2Space X] (h : Triangulable X) :
    Triangulable {x : J → X // Injective x} := by
  obtain ⟨_,⟨T⟩⟩ := h
  obtain ⟨_,U,hu⟩ := coordinate_cells J (T := T) (A := fun _ : Unit => univ)
    (fun _ => OnFaces.univ)
  have he : {x : J → X | ¬ Injective x}ᶜ = {x : J → X | Injective x} := by
    ext x
    exact not_not
  obtain ⟨_,⟨V⟩⟩ := (hu _ CoordinateLocus.fat_diagonal).complement
  exact ⟨_,⟨along (Homeomorph.setCongr he.symm) V⟩⟩

end ANNS.ChapterIII.Triangulations
