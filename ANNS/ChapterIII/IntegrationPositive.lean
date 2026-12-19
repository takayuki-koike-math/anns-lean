module

public import ANNS.ChapterIII.TestBidegree

/-! # ANNS III.2.96. Positivity for the actual distribution, including all weakly semipositive tests -/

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


theorem current_nonnegative (f : Test h a C K (p * 2))
    (hf : ∀ x,∀ L : H p →L[ℂ] H n,0 ≤ atPoint h a C f.val x (fun i ↦ L (Frame.paired p i))) :
    0 ≤ s.current h a b C K f := by
  let := charted b
  obtain ⟨P,hP⟩ := s.positive_weights b (s.pulledCarrier h a C K f)
  rw [s.current_sum h a b C K f P]
  refine Finset.sum_nonneg (fun i _ ↦ ?_)
  unfold chartIntegral
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem (coord b (P.chart i)).open_target.measurableSet] with z hz
  obtain ⟨L,he⟩ := s.density_frame h a b C f.val (P.chart i) z hz
  rw [he,Complex.real_smul]
  exact mul_nonneg ((Positivity.nonneg_iff_coeff _).mpr ⟨_,hP i _,rfl⟩) (hf _ L)

theorem current_positive : PositiveCurrent h a C K p (s.current h a b C K) := by
  intro f hf
  apply s.current_nonnegative h a b C K f
  intro x L
  obtain ⟨v,hv,he⟩ := hf x
  rw [he]
  exact Frame.strong_nonneg L hv

theorem current_weak (hp : p ≤ n) (f : Test h a C K (p * 2)) (hf : Weak h a C p f.val) :
    0 ≤ s.current h a b C K f := by
  apply s.current_nonnegative h a b C K f
  intro x L
  obtain ⟨v,hv,hw,he⟩ := hf x
  rw [he]
  exact Frame.semipositive hp L hv hw

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
