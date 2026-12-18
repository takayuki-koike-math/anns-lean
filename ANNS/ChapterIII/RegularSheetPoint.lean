module

public import ANNS.ChapterIII.SheetWindow
public import ANNS.ChapterIII.DomainInclusion
public import ANNS.ChapterIII.RetractionImage

/-! # ANNS III.2.44. The local sheet is smooth in the reduced ringed-space sense -/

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

namespace Euclidean

open Atlas Oka.AnalyticSheaf
open scoped HolStalk

variable {p : D} {S Y : Set D} {W : Opens D}

open SmoothLocus Parametrization

variable {f : H n → H m} {Z : Set (H n)} {a : H n}

theorem window_at (g : SheetWindow f Z a) (ha : a ∈ Z) :
    At (plain n).object Z a m := by
  let s : g.base → g.source := fun y ↦ ⟨g.sectionMap y,g.inside y.property⟩
  let r : g.source → g.base := fun z ↦ ⟨f z,g.maps z.property⟩
  have hs : (domain g.base).Regular (domain g.source) s :=
    fun y ↦ (domain_map_iff (u := g.sectionMap) y fun _ ↦ rfl).mpr
      (g.hol_section _ y.property)
  have hr : (domain g.source).Regular (domain g.base) r :=
    fun z ↦ (domain_map_iff (u := f) z fun _ ↦ rfl).mpr (g.hol _ z.property)
  have hl : Function.LeftInverse r s := fun y ↦ Subtype.ext (g.right y.val y.property)
  have he : Subtype.val ⁻¹' Z = Set.range s := by
    ext z
    refine ⟨fun hz ↦ ⟨r z,Subtype.ext (g.left z.val z.property hz)⟩,?_⟩
    rintro ⟨y,rfl⟩
    exact g.lands y.property
  let x : g.source := ⟨a,g.point⟩
  have hx : s (r x) = x := Subtype.ext (g.left a g.point ha)
  have H := of_embedding (section_embedding hs hr hl) (r x) (model_pure g.base _)
  rw [hx] at H
  rw [at_open g.point,he]
  exact H

theorem sheet_at (h : LocalSheet f Z a) : At (plain n).object Z a m :=
  window_at h.window.some h.mem

theorem regular_sheet (h : LocalSheet f (ambient S) p.val) : At (model D) S p m :=
  (at_ambient p S).mp (sheet_at h)

end Euclidean

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
