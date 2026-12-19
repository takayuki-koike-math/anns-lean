module

public import ANNS.ChapterIII.PairedNull

/-! # ANNS III.2.96. Integration as a continuous linear functional on the Chapter I test space -/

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

open ManifoldSimplexCurrents

abbrev Centers :=
  letI := h.hausdorff
  letI := a.charted
  letI := a.real ∞
  SmoothBundle.AdaptedCenters (E := H n) (Fin 1 → ℂ) (Trivial R.space (Fin 1 → ℂ))

variable (C : Centers h a) (K : CompactExhaustion R.space)

abbrev Form (r : ℕ) :=
  letI := h.hausdorff
  letI := a.charted
  letI := a.real ∞
  SmoothForms (m := r) C

abbrev Test (r : ℕ) :=
  letI := h.hausdorff
  letI := a.charted
  letI := a.real ∞
  (C.formCover (Fin r)).TestSpace K

/-- Integration via the proper smooth source. The value on tests only uses
the regular locus, as shown below in the comparison with (172). -/
def current : StrongDual ℂ (Test h a C K (p * 2)) := by
  letI := h.hausdorff
  letI := a.charted
  letI := a.real ∞
  letI := s.smooth.hausdorff
  letI := s.sigma b
  letI := charted b
  letI := Atlas.Paired.smooth b ∞
  exact properCurrent C s.project (s.project_smooth h a b) s.proper
    (Pi.basisFun ℝ (Fin (p * 2))) volume (coord b) (oriented b) K

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
