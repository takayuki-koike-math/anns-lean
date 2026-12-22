module

public import ANNS.ChapterIII.CycleCutTest

/-! # ANNS III.2.97. Absolute convergence with compact support only along the analytic set -/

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

variable (g : Form h a C (p * 2)) (hg : IsCompact (supp h a C g ∩ A))

def traceSupport : Compacts s.domain.space := preimageCarrier s.project s.proper ⟨_,hg⟩

def along : ℂ := s.value h a b C g (s.traceSupport h a C g hg)

theorem trace_supported (ha : AnalyticSubset R A) :
    Supported (coord b) (s.traceSupport h a C g hg) (s.density h a b C g) := by
  intro y z _ hz
  apply s.density_zero h a b C g y z
  apply field_off
  exact fun hw ↦ hz ⟨hw,(s.image ha).le (mem_range_self _)⟩

theorem along_eq [Nonempty (regularPart R A)] (ha : AnalyticSubset R A)
    (P : s.Weights b (s.traceSupport h a C g hg)) :
    letI := charted b
    s.along h a b C g hg = finiteIntegral volume (fun i ↦ s.param b (P.chart i))
      (fun i ↦ s.density h a b C g (P.chart i)) (fun i ↦ P.weight i ∘ s.lift) :=
  s.regular_sum h a b C g _ P (s.trace_supported h a b C g hg ha)

theorem density_agrees {g' : Form h a C (p * 2)} (ha : AnalyticSubset R A)
    (he : ∀ x ∈ A,field h a C g x = field h a C g' x) :
    s.density h a b C g = s.density h a b C g' := by
  funext y z
  have ht := he _ ((s.image ha).le (mem_range_self ((coord b y).symm z)))
  unfold field at ht
  unfold density coefficient ManifoldPullback.form
  rw [ht]

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
