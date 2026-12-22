module

public import ANNS.ChapterIII.IntegrationFunctional

/-! # ANNS III.2.96. Top coefficient in an interleaved chart and its local absolute integrability -/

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

abbrev basis (p : ℕ) := Pi.basisFun ℝ (Fin (p * 2))

def density (f : Form h a C (p * 2)) (y : s.domain.space) : Model p → ℂ :=
  letI := h.hausdorff
  letI := a.charted
  letI := a.real ∞
  letI := s.smooth.hausdorff
  letI := s.sigma b
  letI := charted b
  letI := Atlas.Paired.smooth b ∞
  coefficient C s.project (basis p) (coord b y) f

theorem density_integrable (f : Form h a C (p * 2)) (y : s.domain.space) :
    LocallyIntegrableOn (s.density h a b C f y) (coord b y).target volume := by
  let := h.hausdorff
  let := a.charted
  let := a.real ∞
  let := s.smooth.hausdorff
  let := s.sigma b
  let := charted b
  let := Atlas.Paired.smooth b ∞
  exact coefficient_locallyIntegrable C s.project (s.project_smooth h a b) (basis p) volume
    (coord b y) ((oriented b).smooth y) f

theorem density_compatible (f : Form h a C (p * 2)) :
    Compatible (coord b) (s.density h a b C f) := by
  let := h.hausdorff
  let := a.charted
  let := a.real ∞
  let := s.smooth.hausdorff
  let := s.sigma b
  let := charted b
  let := Atlas.Paired.smooth b ∞
  exact coefficients_compatible C s.project (basis p) (coord b) (oriented b) f

def value (f : Form h a C (p * 2)) (L : Compacts s.domain.space) :=
  letI := s.smooth.hausdorff
  letI := s.sigma b
  letI := charted b
  letI := Atlas.Paired.smooth b ∞
  OrientedAtlasIntegral.integral (coord b) volume (oriented b) L (s.density h a b C f)

theorem value_independent (f : Form h a C (p * 2)) (L M : Compacts s.domain.space)
    (hl : Supported (coord b) L (s.density h a b C f))
    (hm : Supported (coord b) M (s.density h a b C f)) :
    s.value h a b C f L = s.value h a b C f M := by
  let := s.smooth.hausdorff
  let := s.sigma b
  let := charted b
  let := Atlas.Paired.smooth b ∞
  exact integral_support_independent (coord b) volume (oriented b) L M _
    (s.density_integrable h a b C f) hl hm (s.density_compatible h a b C f)

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
