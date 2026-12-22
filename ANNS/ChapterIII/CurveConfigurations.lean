module

public import ANNS.ChapterIII.ConfigurationCells
public import ANNS.ChapterIII.BasisUnorderedSpace

/-! # ANNS III.2.55 for configurations of points on curves

In the presence of a relabeling action, closed families can be tested
after lifting to the ordered domain.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Set Function Filter
open scoped Topology Classical Manifold ContDiff
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open SimplicialStars Triangulations

variable {R : LocRingSpC} {A : Set R.space} {m : ℕ}
    {X : Type} [TopologicalSpace X]

open ANNS.ChapterIII.SteinCover.Basis.Configuration Dimension

variable {J L : Type} [Finite J] {F : L → Set R.space}
    {G : Subgroup (Equiv.Perm J)} {V : Opens (J → R.space)}

theorem ordered_curve_configuration (J : Type) [Finite J] (h : IsComplexSpace R)
    (hd : ∀ x, localDim R x ≤ 1) : Triangulable (tuples J h) := by
  let := h.hausdorff
  exact ordered_configurations J (complex_curve_triangulable h hd)

theorem unordered_curve_configuration (J : Type) [Finite J] (h : IsComplexSpace R)
    (hr : Reduced R) (hd : ∀ x, localDim R x ≤ 1) :
    Triangulable (unorderedSpace J h hr).obj.space := by
  let := h.hausdorff
  let := remark_2_30 h
  obtain ⟨_,⟨T⟩⟩ := Symmetric.configurations (⊤ : Subgroup (Equiv.Perm J))
    (complex_curve_triangulable h hd)
  exact ⟨_,⟨along (unorderedSpace J h hr).model.identify T⟩⟩

theorem configuration_cells (h : IsComplexSpace R) (hd : ∀ x, localDim R x ≤ 1)
    (hf : ∀ l, AnalyticSubset R (F l)) (hl : LocallyFinite F)
    (D : Space R V G) (a : Stable G V) (hv : CoordinateLocus F (V : Set (J → R.space))ᶜ) :
    ∃ κ : Type, ∃ U : Triangulation D.obj.space κ,
      ∀ B, RelativeTests F V (D.point ⁻¹' B) → OnFaces U B := by
  let := h.hausdorff
  let := remark_2_30 h
  obtain ⟨_,T,_,ht,_⟩ := complex_curve_subordinate h hd hf hl
    (V := fun _ => univ) (fun _ => Filter.univ_mem)
  obtain ⟨_,U,hu⟩ := Symmetric.open_cells (T := T.triangulation)
    (fun l => OnFaces.of_subcomplex (ht l)) a hv
  let e := D.model.identify
  refine ⟨_,along e U,?_⟩
  intro B hb
  have he : forget G ⁻¹' (e '' B) = D.point ⁻¹' B := by
    ext x
    rw [mem_preimage,← D.identify x]
    exact e.injective.mem_set_image
  simpa only [e.injective.preimage_image] using (hu (e '' B) (he.symm ▸ hb)).preimage e

theorem theorem_2_55_configuration (h : IsComplexSpace R) (hd : ∀ x, localDim R x ≤ 1)
    (hf : ∀ l, AnalyticSubset R (F l)) (hl : LocallyFinite F)
    (D : Space R V G) (a : Stable G V) (hv : CoordinateLocus F (V : Set (J → R.space))ᶜ)
    {S : Set D.obj.space} (hs : AnalyticSubset D.obj S)
    {B : Fin m → Set (vanishing D.obj S).base}
    (ha : RelativeTests F V (D.point ⁻¹' S))
    (hb : ∀ j, RelativeTests F V (D.point ⁻¹' ((vanishing D.obj S).j '' B j))) :
    Triangulates S (fun j => (vanishing D.obj S).j '' B j) := by
  let := D.model.complex.hausdorff
  obtain ⟨_,U,hu⟩ := configuration_cells h hd hf hl D a hv
  refine (hu S ha).triangulates (fun j => hu _ (hb j)) ?_
  rintro j _ ⟨y,_,rfl⟩
  exact (support_vanishing hs).le y.property

theorem unordered_curve_cells (J : Type) [Finite J] (h : IsComplexSpace R)
    (hr : Reduced R) (hd : ∀ x, localDim R x ≤ 1)
    (hf : ∀ l, AnalyticSubset R (F l)) (hl : LocallyFinite F) :
    ∃ κ : Type, ∃ U : Triangulation (unorderedSpace J h hr).obj.space κ,
      ∀ B, RelativeTests F (tuples J h) ((unorderedSpace J h hr).point ⁻¹' B) → OnFaces U B := by
  let := h.hausdorff
  exact configuration_cells h hd hf hl (unorderedSpace J h hr) (stable J h)
    CoordinateLocus.fat_diagonal

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
