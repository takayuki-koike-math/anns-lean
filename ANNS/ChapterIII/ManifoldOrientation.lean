module

public import ANNS.ChapterIII.UnderlyingSmooth
public import ANNS.ChapterI.OrientedAtlasIntegration
public import ANNS.ChapterIII.RiemannSurfaces

/-! # ANNS III.2.1 and III.2.4. Positive atlas in the sense used by I.8.19 -/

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

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace Atlas

variable {A : Atlas X} {B : Atlas Y} {C : Atlas Z} {F : X → Y} {G : Y → Z}
    {x : X} {f g : X → ℂ}

namespace Pure

variable (h : A.Pure n) (k : B.Pure m)

open ANNS.OrientedAtlasIntegral

theorem oriented {ι : Type} {c : ι → OpenPartialHomeomorph X (H n)}
    (hc : ∀ i, A.Admits ⟨n,c i⟩) (cover : ∀ p, ∃ i, p ∈ (c i).source) :
    letI := h.charted
    OrientedCover c := by
  let := h.charted
  let := h.real ∞
  refine ⟨fun i ↦ IsManifold.subset_maximalAtlas ((h.mem_atlas).mpr (hc i)),cover,?_⟩
  intro i j z hz
  exact positive (hc i) (hc j) hz

theorem orientedCover :
    letI := h.charted
    OrientedCover h.coord :=
  h.oriented h.admitted (fun p ↦ ⟨p,h.mem p⟩)

end Pure

end Atlas

open ANNS.ChapterII.Ringed LocRingSpC

variable {R : LocRingSpC}

theorem IsComplexCurve.real_dimension (h : IsComplexCurve R) (p : R.space) :
    Module.finrank ℝ (H (h.1.chart.dimension p)) = 2 := by
  rw [(h.1.chart.dimension_iff.mpr (h.2 p))]
  exact (Atlas.line.real_dim 0)

theorem IsComplexSurface.real_dimension (h : IsComplexSurface R) (p : R.space) :
    Module.finrank ℝ (H (h.1.chart.dimension p)) = 4 := by
  rw [(h.1.chart.dimension_iff.mpr (h.2 p))]
  exact (Atlas.plain 2).real_dim 0

end ANNS.ChapterIII.ComplexGeometry
