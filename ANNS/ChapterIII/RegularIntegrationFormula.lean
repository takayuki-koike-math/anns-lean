module

public import ANNS.ChapterIII.RegularIntegrationChart
public import ANNS.ChapterIII.IntegrationWeights

/-! # ANNS III.2.96. Integrating precisely over the regular chart targets, including neighborhoods of singular points -/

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

variable [Nonempty (regularPart R A)] (f : Form h a C (p * 2)) (y : s.domain.space)
    (w : s.domain.space → ℝ)

theorem regular_integrable (hw : Continuous w) (hc : HasCompactSupport w)
    (hs : tsupport w ⊆ (coord b y).source) :
    IntegrableOn (fun z ↦ w (s.lift ((s.param b y).symm z)) • s.density h a b C f y z)
      (s.param b y).target volume := by
  apply ((chart_weight_integrable volume _ _ (s.density_integrable h a b C f y)
    _ hw hc hs).mono_set (show (s.param b y).target ⊆ (coord b y).target from
      fun _ hz ↦ hz.1)).congr_fun _ (s.param b y).open_target.measurableSet
  intro z hz
  simp only [s.param_symm b y hz]

theorem regular_chart_eq :
    chartIntegral (coord b y) volume (s.density h a b C f y) w =
      chartIntegral (s.param b y) volume (s.density h a b C f y) (w ∘ s.lift) := by
  unfold chartIntegral
  rw [← setIntegral_congr_set (s.param_conull b y)]
  apply setIntegral_congr_fun (s.param b y).open_target.measurableSet
  intro z hz
  simp only [Function.comp_apply,s.param_symm b y hz]

variable (L : Compacts s.domain.space) (P : s.Weights b L)

theorem regular_sum (hf : Supported (coord b) L (s.density h a b C f)) :
    letI := charted b
    s.value h a b C f L = finiteIntegral volume (fun i ↦ s.param b (P.chart i))
      (fun i ↦ s.density h a b C f (P.chart i)) (fun i ↦ P.weight i ∘ s.lift) := by
  let := charted b
  rw [s.value_sum h a b C f L P hf]
  exact Finset.sum_congr rfl (fun i _ ↦ s.regular_chart_eq h a b C f _ _)

theorem absolute :
    letI := charted b
    ∀ i : P.Index, IntegrableOn (fun z ↦ P.weight i (s.lift ((s.param b (P.chart i)).symm z)) •
      s.density h a b C f (P.chart i) z) (s.param b (P.chart i)).target volume := by
  let := charted b
  exact fun i ↦ s.regular_integrable h a b C f _ _
    (P.weight i).property.continuous (P.compact i) (P.subordinate i)

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
