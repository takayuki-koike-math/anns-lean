module

public import ANNS.ChapterIII.CubicPuncture
public import ANNS.ChapterIII.CubicIntrinsic
public import ANNS.ChapterIII.SmoothOpenAtlas

/-! # ANNS III.2.47. Off the node the reduced cubic is a one-dimensional manifold -/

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

open ANNS.Projective Atlas ProjectiveAtlas
open scoped LinearAlgebra.Projectivization

namespace NodalCubic

open AnalyticGeometry AnalyticGeometry.Branches

theorem smooth_off (q : P 2) (hq : q ∈ curve) (hn : q ≠ node) :
    SmoothLocus.At (standard 2).object curve q 1 := by
  let z : target := ⟨q,(target_iff hq).mpr hn⟩
  obtain ⟨p,hp⟩ := embed_range.ge (show z ∈ Subtype.val ⁻¹' curve from hq)
  have hm := SmoothLocus.of_embedding
    (SmoothLocus.section_embedding embed_regular back_regular embed_left) p
    (((standard 1).openAtlas source).pure_iff.mpr
      (open_pure ((standard 1).pure_iff.mp (standard_manifold 1).2.1) source) p)
  rw [hp,embed_range] at hm
  exact (SmoothLocus.atlas_iff _ target curve z).mpr hm

theorem smooth_point (p : J.base) (hp : p ≠ origin) : ModeledAt J.object p 1 :=
  (SmoothLocus.at_iff (R := (standard 2).object) (A := curve) p).mp
    (smooth_off p.val (support.le p.property) (fun h ↦ hp (Subtype.ext h)))

theorem singular_iff (p : J.base) : SingularAt J.object p ↔ p = origin := by
  refine ⟨fun h ↦ by_contra fun hp ↦ h ⟨1,smooth_point p hp⟩,?_⟩
  rintro rfl
  exact singular

end NodalCubic

end ANNS.ChapterIII.ComplexGeometry
