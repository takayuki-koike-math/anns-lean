module

public import ANNS.ChapterIII.MassUnions
public import ANNS.ChapterIII.LiftedBoxes

/-! # ANNS III.2.100. Full resolution independence of local integrability, including compact sets meeting the singular locus -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2050000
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
open scoped TensorProduct

variable {Ω : Opens (H n)} {r : ℕ}

open Restriction
variable (q : R.space) {U : Opens (H n)}

open Plurisubharmonic
variable (t : Source R A) (c : t.smooth.chart.atlas.Pure p) {u : H n → WithBot ℝ}

theorem mass_transfer (ht : t.IntegrableAlong h a c q U u) :
    s.IntegrableAlong h a b q U u := by
  apply mass_iff.mpr
  intro x D hc hs hm
  obtain ⟨x',_,hx'⟩ := hits_component s.modification s.smooth x
  let : Nonempty (regularPart R A) := ⟨s.regularHomeo ⟨x',hx'⟩⟩
  let W := s.compactView h a b q x hc hs hm
  let := charted c
  obtain ⟨P,_⟩ := t.positive_weights c (t.overWindow h a q W)
  let B (i : P.Index) := t.boxOver h a c q W (P.chart i) (P.weight i)
  have hk (i) : IsCompact (B i) :=
    t.box_compact h a c q W _ _ (P.subordinate i)
  let Z (i : P.Index) := D ∩ s.fromBox b t c x (P.chart i) (B i)
  apply goodMass.union (Z := Z)
  · exact fun i ↦ hc.measurableSet.inter (s.fromBox_measurable b t c x _ (hk i))
  · filter_upwards [s.paired_ae b x] with z hz
    refine ⟨fun hd ↦ ?_,fun hh ↦ ?_⟩
    · have hg := (s.param_target b x).mpr ⟨(hs hd).1,hz (hs hd).1⟩
      obtain ⟨i,hi⟩ := s.in_box h a b q t c x W P hg (hs hd) ⟨z,hd,rfl⟩
      exact mem_iUnion.mpr ⟨i,hd,hi⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hh
    exact hi.1
  intro i
  exact s.swap_mass h a b q t c x _ hs hc (hk i)
    (mass_iff.mp ht _ _ (hk i) (t.box_patch h a c q W _ _ (P.subordinate i))
      (t.box_maps h a c q W _ _ (P.subordinate i)))

theorem resolution_independent :
    s.IntegrableAlong h a b q U u ↔ t.IntegrableAlong h a c q U u :=
  ⟨t.mass_transfer h a c q s b,s.mass_transfer h a b q t c⟩

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
