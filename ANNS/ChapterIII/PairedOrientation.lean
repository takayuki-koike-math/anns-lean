module

public import ANNS.ChapterIII.PairedAtlas

/-! # ANNS III.2.96. The interleaved real charts form a positively oriented cover -/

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

namespace Atlas.Paired

open Complex MeasureTheory
open ANNS.OrientedAtlasIntegral

variable {A : Atlas X} {B : Atlas Y} {F : X → Y} {p q : ℕ}

variable (h : A.Pure p)

theorem positive (x y : X) {z : Model p}
    (hz : z ∈ ((coord h x).symm.trans (coord h y)).source) :
    0 < LinearMap.det (fderiv ℝ ((coord h x).symm.trans (coord h y)) z).toLinearMap := by
  have h' := trans_mem h x y hz
  have hu := (Pure.transition (h.admitted x) (h.admitted y)).forward _ h'
  have he := (hu.differentiableAt.restrictScalars ℝ).hasFDerivAt
  have hc := (join p).symm.hasFDerivAt.comp z (he.comp z (join p).hasFDerivAt)
  rw [transition,hc.fderiv]
  exact (h.orientation x y h').trans_eq (LinearMap.det_conj
    (fderiv ℝ ((h.coord x).symm.trans (h.coord y)) (join p z)).toLinearMap
    (join p).symm.toLinearEquiv).symm

theorem oriented :
    letI := charted h
    OrientedCover (coord h) := by
  let := charted h
  let := smooth h ∞
  refine ⟨fun x ↦ IsManifold.subset_maximalAtlas ?_,fun x ↦ ⟨x,mem h x⟩,
    fun x y _ hz ↦ positive h x y hz⟩
  exact mem_range_self x

end Atlas.Paired

end ANNS.ChapterIII.ComplexGeometry
