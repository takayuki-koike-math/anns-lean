module

public import ANNS.ChapterIII.LiftRegularCoordinates

/-! # ANNS III.2.100. Every admissible potential pulls back to a genuine locally integrable potential on the resolution -/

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

open Plurisubharmonic Plurisubharmonic.PotentialCurrent
variable (y : s.domain.space) {u : H n → WithBot ℝ}

variable {s h a b C K q y} {T₀ : StrongDual ℂ (Test h a C K (p*2))}

theorem IntegrableAlong.potential (hm : s.IntegrableAlong h a b q U u)
    (hu : Psh U u) (y : s.domain.space) :
    Potential (s.parameterDomain h a b q y U) (u ∘ s.viewC h a b y q) := by
  let e := Atlas.Paired.join p
  let W := s.parameterDomain h a b q y U
  have hf := s.parameter_sub h a b q y (U := U)
  apply of_dense (proposition_2_83 hu U.isOpen W.isOpen hf.analytic hf.map)
  intro w hw
  rw [_root_.mem_closure_iff]
  intro D ho hd
  let Z := e ⁻¹' (D ∩ (W : Set (H p)))
  have hz : IsOpen Z := (ho.inter W.isOpen).preimage e.continuous
  have hw' : e.symm w ∈ Z := by
    change e (e.symm w) ∈ D ∩ (W : Set (H p))
    rw [e.apply_symm_apply]
    exact ⟨hd,hw⟩
  obtain ⟨r,hr,hi⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hz.mem_nhds hw')
  let L := Metric.closedBall (e.symm w) r
  have hc : IsCompact L := isCompact_closedBall _ _
  have hs : L ⊆ s.patch h a b q y :=
    fun _ h' ↦ ⟨⟨trivial,(hi h').2.1⟩,(hi h').2.2.1⟩
  have hv := (mass_iff.mp hm y L hc hs (fun _ h' ↦ (hi h').2.2.2)).1
  have hv' := Measure.dense_of_ae (((ae_restrict_iff' hc.measurableSet).mp hv).and
    (s.paired_ae b y))
  obtain ⟨z,hb,hz'⟩ := _root_.mem_closure_iff.mp (hv' (e.symm w)) _
    Metric.isOpen_ball (Metric.mem_ball_self hr)
  have hl : z ∈ L := Metric.ball_subset_closedBall hb
  exact ⟨e z,(hi hl).1,hz'.1 hl (gram_regular (hs hl) (hz'.2 (hs hl).1)).ne'⟩

theorem IntegrableAlong.pull (hm : s.IntegrableAlong h a b q U u)
    (hu : Potential U u) (y : s.domain.space) :
    PotentialCurrent.Pull (s.viewC h a b y q) (PotentialCurrent.current U u)
      (PotentialCurrent.current (s.parameterDomain h a b q y U) (u ∘ s.viewC h a b y q)) :=
  ⟨(s.parameter_sub h a b q y).analytic,(s.parameter_sub h a b q y).map,
    u,⟨hu,rfl⟩,hm.potential hu.psh y,rfl⟩

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
