module

public import ANNS.ChapterIII.SymmetricOpen
public import ANNS.ChapterIII.BasisDistinct

/-! # Finite configurations, with arbitrary groups of allowed relabelings -/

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

namespace Symmetric

variable {J L : Type} {F : L → Set X} {G : Subgroup (Equiv.Perm J)}
    {V : Opens (J → X)}


variable [Finite J] [T2Space X] [WeaklyLocallyCompactSpace X]

theorem open_cells {ι : Type} {T : Triangulation X ι} (hf : ∀ l, OnFaces T (F l))
    (a : Stable G V) (hv : CoordinateLocus F (V : Set (J → X))ᶜ) :
    ∃ κ : Type, ∃ U : Triangulation (Orbit G V) κ,
      ∀ B, RelativeTests F V (forget G ⁻¹' B) → OnFaces U B := by
  let := hausdorff G X
  obtain ⟨_,W,hw⟩ := (quotient G X).cells hf
  have hh := hw (excluded G V) (by rw [exclude_eq a]; exact hv)
  obtain ⟨U,hu⟩ := hh.restrict
  obtain ⟨e,he⟩ := restriction a
  refine ⟨_,along e U,?_⟩
  intro B hb
  have h := (hu _ (hw (map G '' adjoinBoundary V (forget G ⁻¹' B)) (by
    rw [stable_adjoin a]
    exact hb.adjoin hv))).preimage e
  rw [trace_eq a he B] at h
  exact h

theorem configurations (G : Subgroup (Equiv.Perm J)) (h : Triangulable X) :
    Triangulable (Orbit G (distinct J X)) := by
  obtain ⟨_,⟨T⟩⟩ := h
  have a : Stable G (distinct J X) := fun π _ x hx =>
    (show Injective x from hx).comp π.injective
  obtain ⟨κ,U,_⟩ := open_cells (T := T) (F := fun _ : Unit => univ)
    (fun _ => OnFaces.univ) a CoordinateLocus.fat_diagonal
  exact ⟨κ,⟨U⟩⟩

end Symmetric
end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
