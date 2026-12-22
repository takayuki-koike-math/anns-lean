module

public import ANNS.ChapterIII.PairedOrientation
public import ANNS.ChapterIII.RegularCycleSource
public import ANNS.ChapterI.ProperIntegrationStokes

/-! # ANNS III.2.96. Negligible exceptional locus for the real volume actually used in integration -/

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

theorem paired_ae (y : s.domain.space) :
    ∀ᵐ z ∂(volume : Measure (Model p)),z ∈ (coord b y).target → (coord b y).symm z ∈ s.good := by
  have := (Atlas.Paired.join p).isAddHaarMeasure_map volume
  exact ae_of_ae_map (Atlas.Paired.join p).continuous.measurable.aemeasurable
    (s.regular_ae b y (Measure.map (Atlas.Paired.join p) volume)) |>.mono fun _ hz hy ↦ hz hy.2

theorem sigma (l : s.smooth.chart.atlas.Pure p) : SigmaCompactSpace s.domain.space := by
  let := s.smooth.hausdorff
  let := s.smooth.countable
  let := charted l
  let := ChartedSpace.locallyCompactSpace (Model p) s.domain.space
  infer_instance

theorem project_smooth :
    letI := charted b
    letI := a.charted
    ContMDiff 𝓘(ℝ,Model p) 𝓘(ℝ,H n) ∞ s.project := map_smooth b a (s.regular_map h) ∞

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
