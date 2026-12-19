module

public import ANNS.ChapterIII.SingleChartValue
public import ANNS.ChapterIII.ProperSingleChart

/-! # ANNS III.2.100. The parametrized family realizes precisely the integration current of (172) -/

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

theorem SingleChart.realizes (hh : s.SingleChart h a b q y U)
    (ht : IsIntegral h a C K A p T₀) (W : Window h a q Ω U) :
    Realizes h a C K q T₀ U Ω (hh.proper.family W.compact W.outer) := by
  refine ⟨W.inner.trans W.outer,W.inner.trans W.chart,hh.proper.inside W.compact W.outer,
    fun η f he ↦ ?_⟩
  have hs : (s.overWindow h a q W : Set s.domain.space) ⊆ (coord b y).source := by
    rw [Atlas.Paired.source]
    exact hh.upstairs W
  let e := Atlas.Paired.join p
  have hf : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  let D := s.parameterDomain h a b q y U
  have hi : e ⁻¹' (D : Set (H p)) ⊆ (coord b y).target :=
    fun _ hz ↦ ⟨trivial,hz.1⟩
  have hz : ∀ z ∈ (coord b y).target \ (e ⁻¹' (D : Set (H p))),
      s.density h a b C f.val y z = 0 := by
    intro z h'
    apply s.extension_supported h a b C K q W he y z h'.1
    intro ho
    exact h'.2 ⟨h'.1.2,s.over_source h a q W ho⟩
  rw [hh.proper.compact_value W.compact W.outer W.inner,
    ht.eq_current s b,single_chart_value W hs he,ProperParam.value,
    ← (paired_lebesgue p).setIntegral_preimage_emb hf,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (coord b y).open_target.measurableSet hi hz]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [ae_restrict_mem (e.continuous.measurable D.isOpen.measurableSet)] with z h'
  have hp : z ∈ s.patch h a b q y := ⟨hi h',h'.2.1⟩
  rw [s.extension_density h a b C K q y he hp,ev_push,Complex.ofReal_one,one_mul]
  rfl

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
