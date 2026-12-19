module

public import ANNS.ChapterIII.PotentialOnResolution

/-! # ANNS III.2.100. Branchwise criterion for the stated integrability hypothesis, via any resolution -/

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

theorem integrableAlong_potential_iff (hu : Psh U u) :
    s.IntegrableAlong h a b q U u ↔
    ∀ y,Potential (s.parameterDomain h a b q y U) (u ∘ s.viewC h a b y q) := by
  refine ⟨fun hm ↦ hm.potential hu,fun hp ↦ ?_⟩
  apply local_mass_iff.mpr
  intro y E hc hs hf
  let P := s.localPiece h a b q y E hc hs
  let e := Atlas.Paired.join p
  have he : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  let W := s.parameterDomain h a b q y U
  have hi : MapsTo e E W := fun _ hz ↦ ⟨(hs hz).1.2,(hs hz).2,hf hz⟩
  constructor
  · have hv := ((paired_lebesgue p).restrict_preimage W.isOpen.measurableSet).quasiMeasurePreserving
    have hv' := hv.ae (hp y).finite
    apply (ae_restrict_iff' hc.measurableSet).mpr
    filter_upwards [(ae_restrict_iff' (e.continuous.measurable W.isOpen.measurableSet)).mp hv']
      with z hz
    exact fun hw _ ↦ hz (hi hw)
  have hg : IntegrableOn (realValue (u ∘ s.viewC h a b y q) ∘ e) E MeasureTheory.volume := by
    have H := ((paired_lebesgue p).integrableOn_comp_preimage he).mpr
      (((hp y).integrable.mono_set hi.image_subset).integrableOn_isCompact (hc.image e.continuous))
    rwa [preimage_image_eq _ e.injective] at H
  exact hg.mul_continuousOn (Frame.J_continuous.comp_continuousOn P.frame) hc

theorem integrableAlong_iff_components (hu : Psh U u) :
    s.IntegrableAlong h a b q U u ↔
    ∀ y,Atlas.NontrivialComponents (s.parameterDomain h a b q y U) (u ∘ s.viewC h a b y q) := by
  rw [integrableAlong_potential_iff hu]
  exact forall_congr' fun y ↦ PotentialCurrent.admissible_iff
    (proposition_2_83 hu U.isOpen (s.parameterDomain h a b q y U).isOpen
      (s.parameter_sub h a b q y).analytic (s.parameter_sub h a b q y).map)

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
