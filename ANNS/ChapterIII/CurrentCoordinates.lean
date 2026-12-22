module

public import ANNS.ChapterIII.IntegrationBidegree
public import ANNS.ChapterIII.IntegrationPositive
public import ANNS.ChapterIII.TraceSpecialCases

/-! # ANNS III.2.96. No auxiliary assumption on the choice of the ambient Chapter I test space -/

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

theorem nonempty_centers : Nonempty (Centers h a) := by
  let := h.hausdorff
  let := a.charted
  let := a.real ∞
  let := h.countable
  let := ChartedSpace.locallyCompactSpace (H n) R.space
  exact SmoothBundle.nonempty_adaptedCenters (E := H n) (Fin 1 → ℂ) (Trivial R.space (Fin 1 → ℂ))

def centers : Centers h a := (nonempty_centers h a).some

def exhaustion (l : h.chart.atlas.Pure n) : CompactExhaustion R.space := by
  let := h.hausdorff
  let := h.countable
  let := l.charted
  let := ChartedSpace.locallyCompactSpace (H n) R.space
  exact CompactExhaustion.choice R.space

abbrev Tests (r : ℕ) := Test h a (centers h a) (exhaustion h a) r

def standard : StrongDual ℂ (Tests h a (p * 2)) :=
  s.current h a b (centers h a) (exhaustion h a)

theorem exhaustions (K' : CompactExhaustion R.space) (f : Test h a C K (p * 2)) :
    letI := h.hausdorff
    letI := a.charted
    letI := a.real ∞
    s.current h a b C K' ((C.formCover (Fin (p*2))).changeExhaustion K K' f) =
      s.current h a b C K f := rfl

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
