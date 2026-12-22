module

public import ANNS.ChapterIII.TestBidegree

/-! # ANNS III.2.96. The integration functional annihilates every different bidegree -/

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


theorem current_other_type {r t : ℕ} (hd : (p,p) ≠ (r,t))
    (f : Test h a C K (p * 2)) (hf : HasType h a C r t f.val) :
    s.current h a b C K f = 0 := by
  let := charted b
  obtain ⟨P,_⟩ := s.positive_weights b (s.pulledCarrier h a C K f)
  rw [s.current_sum h a b C K f P]
  refine Finset.sum_eq_zero (fun i _ ↦ ?_)
  unfold chartIntegral
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem (coord b (P.chart i)).open_target.measurableSet] with z hz
  obtain ⟨L,he⟩ := s.density_frame h a b C f.val (P.chart i) z hz
  obtain ⟨v,hv,hw⟩ := hf (s.project ((coord b (P.chart i)).symm z))
  rw [he,hw,Frame.other_degree L hv hd,smul_zero]
  rfl

theorem current_type (hp : p ≤ n) :
    PureCurrent h a C K (n-p) (n-p) (p * 2) (s.current h a b C K) := by
  refine ⟨by omega,?_⟩
  intro r t _ hd f hf
  refine s.current_other_type h a b C K ?_ f hf
  rintro he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  exact hd (Prod.ext (by dsimp; omega) (by dsimp; omega))

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
