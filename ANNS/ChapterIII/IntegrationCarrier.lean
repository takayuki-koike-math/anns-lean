module

public import ANNS.ChapterIII.IntegrationWeights

/-! # ANNS III.2.96. The coefficient support bound and the current on a compact test -/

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

variable (f : Test h a C K (p * 2))

def carrier (g : Test h a C K k) : Compacts R.space :=
  letI := h.hausdorff
  letI := a.charted
  letI := a.real ∞
  (C.formCover (Fin k)).sectionCarrier g

def pulledCarrier (g : Test h a C K k) : Compacts s.domain.space :=
  preimageCarrier s.project s.proper (carrier h a C K g)

theorem density_supported : Supported (coord b) (s.pulledCarrier h a C K f)
    (s.density h a b C f.val) := by
  let := h.hausdorff
  let := a.charted
  let := a.real ∞
  let := s.smooth.hausdorff
  let := s.sigma b
  let := charted b
  let := Atlas.Paired.smooth b ∞
  exact coefficients_supported_preimage C s.project (basis p) (coord b) f.val
    ((C.formCover (Fin (p * 2))).sectionCarrier_supported f)

theorem current_eq : s.current h a b C K f =
    s.value h a b C f.val (s.pulledCarrier h a C K f) := by
  let := h.hausdorff
  let := a.charted
  let := a.real ∞
  let := s.smooth.hausdorff
  let := s.sigma b
  let := charted b
  let := Atlas.Paired.smooth b ∞
  exact properCurrent_apply C s.project (s.project_smooth h a b) s.proper (basis p) volume
    (coord b) (oriented b) K f (carrier h a C K f)
    ((C.formCover (Fin (p * 2))).sectionCarrier_supported f)

theorem current_sum (P : s.Weights b (s.pulledCarrier h a C K f)) :
    letI := charted b
    s.current h a b C K f = ∑ i : P.Index, chartIntegral (coord b (P.chart i)) volume
       (s.density h a b C f.val (P.chart i)) (P.weight i) := by
  rw [s.current_eq h a b C K f]
  exact s.value_sum h a b C f.val _ P (s.density_supported h a b C K f)

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
