import ANNS.ChapterIII.CurveConfigurations

/-! ANNS III.2.55 for symmetric powers, ordered and unordered configurations. -/

open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open ANNS.ChapterIII.Triangulations
open ANNS.ChapterIII.SteinCover.Basis.Configuration
open ANNS.SimplicialStars TopologicalSpace Set Dimension

variable {J : Type} [Finite J] {R : LocRingSpC}
    {X : Type} [TopologicalSpace X] [T2Space X]

example {ι : Type} {T : Triangulation X ι} {S B : Set X} (hs : OnFaces T S) (hb : OnFaces T B) :
    ∃ κ : Type, ∃ U : Triangulation (↥(Sᶜ : Set X)) κ, OnFaces U (Subtype.val ⁻¹' B) := by
  obtain ⟨U,hu⟩ := hs.restrict
  exact ⟨_,U,hu _ hb⟩

example (h : Triangulable X) : Triangulable {x : J → X // Function.Injective x} :=
  ordered_configurations J h

example [WeaklyLocallyCompactSpace X] (G : Subgroup (Equiv.Perm J)) (h : Triangulable X) :
    Triangulable (Orbit G (distinct J X)) :=
  Symmetric.configurations G h

variable (h : IsComplexSpace R) (hd : ∀ x, localDim R x ≤ 1)

include h hd

example : Triangulable (Orbit (⊤ : Subgroup (Equiv.Perm J)) (⊤ : Opens (J → R.space))) :=
  curve_symmetric_power ⊤ h hd

example : Triangulable (tuples J h) := ordered_curve_configuration J h hd

example (hr : Reduced R) : Triangulable (unorderedSpace J h hr).obj.space :=
  unordered_curve_configuration J h hr hd

example (hr : Reduced R) {A : Set R.space} (ha : AnalyticSubset R A)
    {B : Set (unorderedSpace J h hr).obj.space}
    (he : ∀ x : tuples J h, (unorderedSpace J h hr).point x ∈ B ↔ ∃ i, x.val i ∈ A) :
    ∃ κ : Type, ∃ U : Triangulation (unorderedSpace J h hr).obj.space κ, OnFaces U B := by
  obtain ⟨κ,U,hu⟩ := unordered_curve_cells J h hr hd (F := fun _ : Unit => A)
    (fun _ => ha) (locallyFinite_of_finite _)
  let C := ⋃ i : J, {x : J → R.space | x i ∈ A}
  have hc : CoordinateLocus (fun _ : Unit => A) C :=
    CoordinateLocus.iUnion fun i => CoordinateLocus.member i () (analytic_closed ha)
  have he' : (unorderedSpace J h hr).point ⁻¹' B = Subtype.val ⁻¹' C := by
    ext x
    simp only [C,mem_preimage,he,mem_iUnion,mem_ofPred_eq]
  refine ⟨κ,U,hu _ ?_⟩
  rw [he']
  exact hc.trace _
