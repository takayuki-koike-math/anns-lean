module

public import ANNS.ChapterIII.IntegrationUnique

/-! # ANNS III.2.96. Order zero along the regular locus and the support bound for the current -/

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

def field (g : Form h a C k) :=
  letI := h.hausdorff
  letI := a.charted
  letI := a.real ∞
  scalarForm C g

def supportedOn (D : Set R.space) (r : ℕ) (T : StrongDual ℂ (Test h a C K r)) : Prop :=
  ∀ f : Test h a C K r, (∀ x ∈ D,field h a C f.val x = 0) → T f = 0

theorem density_zero (g : Form h a C (p * 2)) (y : s.domain.space) (z : Model p)
    (hz : field h a C g (s.project ((coord b y).symm z)) = 0) :
    s.density h a b C g y z = 0 := by
  unfold density coefficient ManifoldPullback.form
  unfold field at hz
  rw [hz]
  rfl

theorem regular_support : supportedOn h a C K (regularPart R A) (p * 2) (s.current h a b C K) := by
  intro f hf
  let := charted b
  obtain ⟨P,_⟩ := s.positive_weights b (s.pulledCarrier h a C K f)
  rw [s.current_sum h a b C K f P]
  apply Finset.sum_eq_zero
  intro i _
  unfold chartIntegral
  apply integral_eq_zero_of_ae
  have ht := (coord b (P.chart i)).open_target.measurableSet
  filter_upwards [ae_restrict_mem ht,ae_restrict_of_ae (s.paired_ae b (P.chart i))] with z hz hgood
  rw [s.density_zero h a b C f.val _ z (hf _ ((s.good_iff).mp (hgood hz))),smul_zero]
  rfl

theorem support_subset (ha : AnalyticSubset R A) :
    supportedOn h a C K A (p * 2) (s.current h a b C K) := by
  intro f hf
  apply s.regular_support h a b C K f
  intro x hx
  rw [← s.good_image] at hx
  obtain ⟨y,_,rfl⟩ := hx
  exact hf _ ((s.image ha).le (mem_range_self y))

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
