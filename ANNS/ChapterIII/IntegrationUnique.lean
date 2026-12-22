module

public import ANNS.ChapterIII.CompareIntegration
public import ANNS.ChapterIII.IntegrationClosed

/-! # ANNS III.2.96. Independence of every choice of smooth proper source, including the empty cycle -/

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

theorem empty_current [IsEmpty (regularPart R A)] :
    s.current h a b C K = 0 := by
  have hs (x : s.domain.space) : False := by
    obtain ⟨y,_,hy⟩ := hits_component s.modification s.smooth x
    exact isEmptyElim (s.regularHomeo ⟨y,hy⟩)
  let := charted b
  apply ContinuousLinearMap.ext
  intro f
  obtain ⟨P,_⟩ := s.positive_weights b (s.pulledCarrier h a C K f)
  rw [s.current_sum h a b C K f P]
  exact Finset.sum_eq_zero (fun i _ ↦ (hs (P.chart i)).elim)

theorem current_unique (u : Source R A) (c : u.smooth.chart.atlas.Pure p) :
    s.current h a b C K = u.current h a c C K := by
  cases isEmpty_or_nonempty (regularPart R A)
  · rw [s.empty_current h a b C K,u.empty_current h a c C K]
  · exact ContinuousLinearMap.ext (s.compare_of_nonempty h a b u c C K)

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
