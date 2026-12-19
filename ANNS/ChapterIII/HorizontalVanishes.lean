module

public import ANNS.ChapterIII.RationalLelongLevels

/-! # ANNS III.2.103. A horizontal test vanishes outside the inverse image of its scalar support -/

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

namespace Integration

open Reduction Modification Resolution Dimension LocRingSpC
attribute [local instance] OpenLift.incl_open
open scoped ENat

variable {p q : ℕ} {S : LocRingSpC} {π : T ⟶ R}

namespace Source
open Atlas.Paired MeasureTheory Bundle ManifoldPullback OrientedAtlasIntegral

variable (s : Source R A) (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (b : s.smooth.chart.atlas.Pure p)

open ManifoldSimplexCurrents ManifoldExteriorDerivative

variable (C : Centers h a) (K : CompactExhaustion R.space)

open Bidegree
open scoped ComplexOrder


open ChartScalarReconstruction
open scoped Manifold

variable {h a C K} {q : R.space} {ψ : H n → ℂ} {L : H n →L[ℂ] H p}
    {f : Test h a C K (p*2)}

theorem Horizontal.vanish (hf : Horizontal h a C K q L ψ f) (hx : x ∈ (a.coord q).source)
    (hz : ψ (a.coord q x) = 0) : field h a C f.val x = 0 := by
  let := h.hausdorff
  let := a.charted
  let := a.real ∞
  have he := hf.on_chart _ ((a.coord q).map_source hx)
  rw [hz] at he
  have he := he.trans (zero_smul ℂ (horizontal L))
  change scalarForm C f.val x = 0
  rw [← section_coordinate (a.coord q) (a.orientedCover.smooth q) (scalarForm C f.val) hx]
  unfold reconstruct
  change coordinate (a.coord q) (scalarForm C f.val) (a.coord q x) = 0 at he
  rw [he]
  rfl

theorem Horizontal.off_region {φ : Bidegree.Test (Atlas.Potential.region ⟨n,a.coord q⟩ U)}
    (hf : Horizontal h a C K q L φ f) (hx : x ∉ U) :
    field h a C f.val x = 0 := by
  by_cases hh : x ∈ (a.coord q).source
  · apply hf.vanish hh
    apply φ.zero_on_compl
    intro he
    have hy : (a.coord q).symm (a.coord q x) ∈ U := he.2
    exact hx (by rwa [(a.coord q).left_inv hh] at hy)
  exact hf.off x hh

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
