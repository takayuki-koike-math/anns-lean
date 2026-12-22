module

public import ANNS.ChapterIII.DensityTransition
public import ANNS.ChapterIII.RegularWeights

/-! # ANNS III.2.96. Comparing integration currents defined using two unrelated resolutions -/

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

variable (u : Source R A) (c : u.smooth.chart.atlas.Pure p)
    [Nonempty (regularPart R A)]

variable (C : Centers h a) (K : CompactExhaustion R.space) (f : Test h a C K (p * 2))

theorem formula_172 (P : s.Weights b (s.pulledCarrier h a C K f)) :
    letI := charted b
    s.current h a b C K f = finiteIntegral volume (fun i ↦ s.param b (P.chart i))
      (fun i ↦ s.density h a b C f.val (P.chart i)) (fun i ↦ P.weight i ∘ s.lift) :=
  (s.current_eq h a b C K f).trans
    (s.regular_sum h a b C f.val _ P (s.density_supported h a b C K f))

theorem compare_of_nonempty :
    s.current h a b C K f = u.current h a c C K f := by
  let := charted b
  let := charted c
  obtain ⟨P,_⟩ := s.positive_weights b (s.pulledCarrier h a C K f)
  obtain ⟨Q,_⟩ := u.positive_weights c (u.pulledCarrier h a C K f)
  rw [s.formula_172 h a b C K f P,u.formula_172 h a c C K f Q]
  apply finiteIntegral_independent volume _ _ _ _ (bound (A := A) h a C K f) _ _
    (s.reg_subordinate b _ P) (u.reg_subordinate c _ Q)
    (s.reg_one h a b C K f P) (u.reg_one h a c C K f Q)
    (fun i ↦ s.reg_support h a b C K f (P.chart i))
    (fun j ↦ u.reg_support h a c C K f (Q.chart j))
  · intro i j
    exact s.mixed h a b u C f.val _ P (Q.weight j) (Q.weight j).property.continuous (Q.compact j) i
  · intro j i
    exact u.mixed h a c s C f.val _ Q (P.weight i) (P.weight i).property.continuous (P.compact i) j
  · exact fun i j _ hz ↦ (s.swap_differentiable b u c (P.chart i) (Q.chart j) hz).differentiableWithinAt
  · exact fun i j _ hz ↦ s.swap_positive b u c (P.chart i) (Q.chart j) hz
  · exact fun i j _ hz ↦ s.density_swap h a b u c C f.val (P.chart i) (Q.chart j) hz

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
