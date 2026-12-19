module

public import ANNS.ChapterIII.IntegrationFunctional

/-! # ANNS III.2.96. Stokes on the proper source gives closedness including at the singular set -/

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

def Closed : (r : ℕ) → StrongDual ℂ (Test h a C K r) → Prop
  | 0, _ => True
  | r+1, u =>
    letI := h.hausdorff
    letI := a.charted
    letI := a.real ∞
    ∀ d, currentD (p := r) C K d u = 0

theorem current_closed :
    Closed h a C K (p * 2) (s.current h a b C K) := by
  cases p with
  | zero => exact True.intro
  | succ p =>
    let := h.hausdorff
    let := a.charted
    let := a.real ∞
    let := s.smooth.hausdorff
    let := s.sigma b
    let := charted b
    let := Atlas.Paired.smooth b ∞
    exact fun q ↦ properCurrent_closed (n := p.succ * 1 + p) C s.project
      (s.project_smooth h a b) s.proper (coord b) (oriented b) K q

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
