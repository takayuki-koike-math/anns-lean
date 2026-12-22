module

public import ANNS.ChapterIII.RegularSheetValue
public import ANNS.ChapterIII.SeriesRealization
public import ANNS.ChapterIII.SeriesFinite
public import ANNS.ChapterIII.RegularSheetRealization

/-! # ANNS III.2.100. A single-sheet realization of the direct chart trace. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2270000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.RegularIntegration

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open ANNS.ChapterIII ComplexGeometry
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules
open ComplexGeometry.AnalyticGeometry
open LocalCoordinates
open ComplexGeometry.AnalyticGeometry.Integration
open Reduction Modification Resolution Dimension LocRingSpC
attribute [local instance] OpenLift.incl_open
open scoped ENat
variable {R T : LocRingSpC} {x : R.space}  {n m k p : ℕ}
    {A B : Set R.space}
open Atlas.Paired MeasureTheory Bundle ManifoldPullback OrientedAtlasIntegral
open ManifoldSimplexCurrents ManifoldExteriorDerivative
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source (Centers Form Test basis localForm)
variable (s : Param R A) (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (b : s.smooth.chart.atlas.Pure p)
    (C : Centers h a) (K : CompactExhaustion R.space)

open Bidegree
open ComplexGeometry.AnalyticGeometry.Integration.Source
open ComplexGeometry.AnalyticGeometry.Integration.Restriction
open scoped TensorProduct
variable {Ω U V D : Opens (H n)} (q : R.space)
    (W : Window h a q Ω U) (y : s.domain.space) (w : s.domain.space → ℝ)

namespace Param


variable {s h a b C K q y} {T₀ : StrongDual ℂ (Test h a C K (p*2))}

theorem SheetChart.realizes (hh : s.SheetChart h a b q y U)
    (ha : AnalyticSubset R A) (hp : ∀ z,localDim (subspace R A) z = p)
    (ht : T₀ = s.current h a b C K ha hp) (W : Window h a q Ω U) :
    Source.Direct.Realizes h a C K q T₀ U Ω (hh.proper.family W.compact W.outer).series := by
  let Q := hh.proper.family W.compact W.outer
  refine ⟨W.inner.trans W.outer,W.inner.trans W.chart,Q.series_inside (hh.proper.inside W.compact W.outer),
    fun η f he ↦ ?_⟩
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
    exact h'.2 ⟨h'.1.2,(s.over_source h a q W ho).1,W.outer (s.over_source h a q W ho).2⟩
  change Q.series.functional Ω (Q.series_mass Q.one) η = _
  rw [Q.series_functional Ω Q.one]
  rw [hh.proper.compact_value W.compact W.outer W.inner,
    ht,hh.value C K ha hp W he,ProperParam.value,
    ← (paired_lebesgue p).setIntegral_preimage_emb hf,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (coord b y).open_target.measurableSet hi hz]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [ae_restrict_mem (e.continuous.measurable D.isOpen.measurableSet)] with z h'
  have hp : z ∈ s.patch h a b q y := ⟨hi h',h'.2.1⟩
  rw [s.extension_density h a b C K q y he hp,ev_push,Complex.ofReal_one,one_mul]
  rfl

end Param

end ANNS.ChapterIII.RegularIntegration
