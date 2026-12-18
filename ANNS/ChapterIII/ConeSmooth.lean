module

public import ANNS.ChapterIII.ConeSheetEquations
public import ANNS.ChapterIII.ConeVertex
public import ANNS.ChapterIII.SmoothOpenAtlas
public import ANNS.ChapterIII.OpenRegularity
public import ANNS.ChapterIII.RetractionImage

/-! # ANNS III.2.68. The sheets identify the entire smooth locus away from the vertex -/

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

namespace QuadraticCone

open Atlas AnalyticGeometry AnalyticGeometry.Dimension AnalyticGeometry.Fractions
open AnalyticGeometry.LocalEquation
open QuotientCoherence (germAt)
open scoped nonZeroDivisors ENat

namespace Sheet

open Ramification.Square

variable (u : Data)

theorem front_regular :
    (Node.A.openAtlas (src u)).Regular (A.openAtlas (tgt u)) (front u) := by
  intro p
  rw [to_open_iff]
  exact (regular_open (F := Φ) fun _ ↦ rfl).mpr (regular p.val)

theorem inverse_regular :
    (A.openAtlas (tgt u)).Regular (Node.A.openAtlas (src u)) (inverse u) := by
  intro p
  rw [to_open_iff]
  apply (regular_open (F := back u) fun _ ↦ rfl).mpr
  exact regular_plain.mpr (plain_iff.mpr (back_analytic u p.property))

theorem smooth_image (w : src u) :
    SmoothLocus.At A.object cone (Φ w.val) 2 := by
  have hm := SmoothLocus.of_embedding
    (SmoothLocus.section_embedding (front_regular u) (inverse_regular u) (left_inverse u)) w
    ((Node.A.openAtlas (src u)).pure_iff.mpr (open_pure (plain_pure 2) (src u)) w)
  rw [image] at hm
  exact (SmoothLocus.atlas_iff A (tgt u) cone (front u w)).mpr hm

theorem smooth_iff (p : J.base) : SmoothLocus.At A.object cone p.val 2 ↔ ModeledAt X p 2 := by
  have e := fun q : (AnalyticGeometry.vanishing A.object cone).base ↦
    SmoothLocus.at_iff (R := A.object) (A := cone) (n := 2) q
  rw [atlas_vanishing] at e
  exact e p

theorem smooth_off (p : X.space) (hp : p ≠ vertex) : ModeledAt X p 2 := by
  obtain ⟨w,rfl⟩ := onto p
  obtain ⟨u,hu⟩ := exists_at (mt (pi_zero w).mpr hp)
  apply (smooth_iff _).mp
  change SmoothLocus.At A.object cone (point (π w)) 2
  rw [point_pi]
  exact smooth_image u ⟨w,hu⟩

theorem singular_iff (p : X.space) : SingularAt X p ↔ p = vertex := by
  refine ⟨fun h ↦ by_contra fun hp ↦ h ⟨2,smooth_off p hp⟩,?_⟩
  rintro rfl
  exact singular_vertex

end Sheet

end QuadraticCone

end ANNS.ChapterIII.ComplexGeometry
