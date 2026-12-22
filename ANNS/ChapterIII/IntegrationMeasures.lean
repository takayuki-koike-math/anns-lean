module

public import ANNS.ChapterIII.ComplexScalarImage
public import ANNS.ChapterIII.IntegrationMultiplier

/-! # ANNS III.2.96. All scalar coefficients are finite complex linear combinations of finite measures concentrated on the regular locus -/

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

open scoped BoundedContinuousFunction
open Coefficients

def MeasureCoefficients (D : Set R.space) (k : ℕ) (T : StrongDual ℂ (Test h a C K k)) : Prop :=
  letI := borel R.space
  ∀ f : Test h a C K k,∃ S ∈ measures D,∀ (φ : R.space →ᵇ ℂ) (hφ : SmoothScalar h a φ),
    T (mulTest h a C K hφ f) = S φ

theorem measure_coefficients :
    MeasureCoefficients h a C K (regularPart R A) (p * 2) (s.current h a b C K) := by
  let := borel R.space
  have : BorelSpace R.space := ⟨rfl⟩
  let := charted b
  intro f
  obtain ⟨P,_⟩ := s.positive_weights b (s.pulledCarrier h a C K f)
  let d := fun i ↦ coord b (P.chart i)
  let τ := fun i ↦ s.project ∘ (d i).symm
  let F := fun i z ↦ P.weight i ((d i).symm z) • s.density h a b C f.val (P.chart i) z
  let ν := fun i ↦ (volume : Measure (Model p)).restrict (d i).target
  refine ⟨∑ i : P.Index,weighted (τ i) (ν i) (F i),?_,?_⟩
  · apply Submodule.sum_mem
    intro i _
    have hm := (d i).open_target.measurableSet
    have ht : AEMeasurable (τ i) (ν i) :=
      (s.proper.continuous.comp_continuousOn (d i).continuousOn_symm).aemeasurable hm
    apply weighted_complex ht _ (s.weighted_integrable h a b C f.val _ P i)
    filter_upwards [ae_restrict_mem hm,ae_restrict_of_ae (s.paired_ae b (P.chart i))] with z hz he
    exact s.good_iff.mp (he hz)
  · intro φ hφ
    rw [s.current_mul_sum h a b C K hφ f P,Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    unfold chartIntegral weighted
    apply MeasureTheory.integral_congr_ae
    filter_upwards with z
    simp only [F,τ,d,Function.comp_apply,s.density_mul h a b C K hφ f,
      Complex.real_smul]
    ring

theorem order_zero {D : Set R.space} {T : StrongDual ℂ (Test h a C K k)}
    (ht : MeasureCoefficients h a C K D k T) (f : Test h a C K k) :
    ∃ M : ℝ,0 ≤ M ∧ ∀ (φ : R.space →ᵇ ℂ) (hφ : SmoothScalar h a φ),
      ‖T (mulTest h a C K hφ f)‖ ≤ M * ‖φ‖ := by
  let := borel R.space
  obtain ⟨S,hs,he⟩ := ht f
  obtain ⟨M,hm,hw⟩ := bounded hs
  exact ⟨M,hm,fun φ hφ ↦ (congrArg norm (he φ hφ)).trans_le (hw φ)⟩

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
