module

public import ANNS.ChapterIII.LocalNormalCrossings

/-! # ANNS III.2.73. Transfer of normal crossings and smoothness away from centers. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Surface

open LocRingSpC Atlas PointBlowup Modification Resolution

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {M : Atlas X} {N : Atlas Y}

open Crossings

variable {φ : T ⟶ R} {y : T.space}

theorem normal_away (h : Over φ A) (hy : φ.val.base y ∉ A)
    (hn : NormalAt R B (φ.val.base y)) :
    NormalAt T (φ.val.base ⁻¹' B) y := by
  obtain ⟨Z,i,hi,e,hu⟩ := h.away
  obtain ⟨q,rfl⟩ := e.ge (show y ∈ φ.val.base ⁻¹' Aᶜ from hy)
  exact NormalAt.open_image i (normal_restrict (i ≫ φ) (x := q) hn)

theorem smooth_off (h : Over φ A) (hy : φ.val.base y ∉ A) (hc : IsClosed B) :
    SmoothLocus.At T (strict φ A B) y n ↔ SmoothLocus.At R B (φ.val.base y) n := by
  obtain ⟨Z,i,hi,e,hu⟩ := h.away
  obtain ⟨q,rfl⟩ := e.ge (show y ∈ φ.val.base ⁻¹' Aᶜ from hy)
  rw [SmoothLocus.open_iff i]
  have eq : i.val.base ⁻¹' strict φ A B = (i ≫ φ).val.base ⁻¹' B := by
    ext z
    exact strict_off φ hc (e.le (mem_range_self z))
  rw [eq]
  exact (SmoothLocus.open_iff (x := q) (i ≫ φ) B).symm

theorem normal_image (h : Over φ A) (hy : φ.val.base y ∉ A)
    (hn : NormalAt T (φ.val.base ⁻¹' B) y) :
    NormalAt R B (φ.val.base y) := by
  obtain ⟨Z,i,hi,e,hu⟩ := h.away
  obtain ⟨q,rfl⟩ := e.ge (show y ∈ φ.val.base ⁻¹' Aᶜ from hy)
  exact NormalAt.open_image (i ≫ φ) (x := q) (normal_restrict i hn)

end Surface

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
