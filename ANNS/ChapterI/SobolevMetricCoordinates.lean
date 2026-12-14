module

public import ANNS.ChapterI.HermitianChartDensities
public import ANNS.ChapterI.SobolevNormFormula

/-! # Hermitian metric energy in the actual Sobolev charts

The density is ordinary positive continuous geometric data on each chart.
The comparison constants are consequences of compactness of the partition
carriers, not additional analytic assumptions.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
open Set Function Filter Topology Bundle MeasureTheory
open scoped ContDiff Manifold Classical

namespace ANNS.SmoothBundle.CoordinateCover

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,NormedAddCommGroup (B x)] [∀ x,NormedSpace ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (P : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source))

/-- Local expressions of a positive continuous volume density. -/
structure PositiveChartDensity where
  density : C.Index → (Fin n → ℝ) → ℝ
  continuous : ∀ j,ContinuousOn (density j) (C.chart j).target
  positive : ∀ j y,y ∈ (C.chart j).target → 0 < density j y

def chartBase (j : C.Index) (y : (C.chart j).target) : (C.trivialization j).baseSet :=
  ⟨(C.chart j).symm y,C.source_subset j ((C.chart j).map_target y.property)⟩

omit [∀ x,NormedSpace ℂ (B x)] [VectorBundle ℂ (Fin r → ℂ) B] in
theorem chartBase_continuous (j : C.Index) : Continuous (C.chartBase j) :=
  (continuousOn_iff_continuous_domRestrict.mp (C.chart j).continuousOn_symm).subtype_mk _

def sobolevVector (f : C.compatible) (i : P.Index) (y : Fin n → ℝ) : Fin r → ℂ :=
  fun a ↦ C.sobolevCoordinate P f i a y

theorem sobolevVector_continuous (f : C.compatible) (i : P.Index) :
    Continuous (C.sobolevVector P f i) :=
  continuous_pi (fun a ↦ (C.sobolevCoordinate_smooth P f i a).continuous)

theorem sobolevCoordinate_zero_outside_carrier (f : C.compatible) (i : P.Index) (a : Fin r)
    {y : Fin n → ℝ} (hy : y ∉ C.sobolevCarrier P i) : C.sobolevCoordinate P f i a y=0 := by
  by_cases ht : y ∈ (C.chart (P.chart i)).target
  · rw [sobolevCoordinate,indicator_of_mem ht,C.sobolevRaw_zero P f i a y ht hy]
  · exact indicator_of_notMem ht _

theorem sobolevVector_zero_outside_carrier (f : C.compatible) (i : P.Index)
    {y : Fin n → ℝ} (hy : y ∉ C.sobolevCarrier P i) : C.sobolevVector P f i y=0 := by
  funext a
  exact C.sobolevCoordinate_zero_outside_carrier P f i a hy

theorem sobolevVector_fiber (f : C.compatible) (i : P.Index) {y : Fin n → ℝ}
    (hy : y ∈ (C.chart (P.chart i)).target) :
    (C.trivialization (P.chart i)).symmₗ ℂ ((C.chart (P.chart i)).symm y)
      (C.sobolevVector P f i y)=
      (P.weight i ((C.chart (P.chart i)).symm y) : ℂ) • C.glue f ((C.chart (P.chart i)).symm y) := by
  have hv : C.sobolevVector P f i y=
      (P.weight i ((C.chart (P.chart i)).symm y) : ℂ) •
      ((C.trivialization (P.chart i)).linearMapAt ℂ ((C.chart (P.chart i)).symm y)
        (C.glue f ((C.chart (P.chart i)).symm y))) := by
    rw [C.coordinate_glue f (P.chart i) hy]
    funext a
    exact indicator_of_mem hy _
  rw [hv,map_smul,(C.trivialization (P.chart i)).symmₗ_linearMapAt
    (C.source_subset (P.chart i) ((C.chart (P.chart i)).map_target hy))]

variable (g : HermitianMetric.ContinuousMetric (Fin r → ℂ) B) (ρ : C.PositiveChartDensity)

def sobolevMetricIntegrand (f : C.compatible) (i : P.Index) (y : Fin n → ℝ) : ℝ :=
  ρ.density (P.chart i) y *
    (g.metricNorm ((C.chart (P.chart i)).symm y)
      ((C.trivialization (P.chart i)).symmₗ ℂ ((C.chart (P.chart i)).symm y)
        (C.sobolevVector P f i y)))^2

theorem sobolevMetricIntegrand_continuousOn (f : C.compatible) (i : P.Index) :
    ContinuousOn (C.sobolevMetricIntegrand P g ρ f i) (C.chart (P.chart i)).target := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact (continuousOn_iff_continuous_domRestrict.mp (ρ.continuous (P.chart i))).mul
    (((g.coordinateNorm_continuous (C.trivialization (P.chart i))).comp
      ((C.chartBase_continuous (P.chart i)).prodMk
        ((C.sobolevVector_continuous P f i).comp continuous_subtypeVal))).pow 2)

theorem sobolevMetricIntegrand_nonneg (f : C.compatible) (i : P.Index) {y : Fin n → ℝ}
    (hy : y ∈ (C.chart (P.chart i)).target) : 0 ≤ C.sobolevMetricIntegrand P g ρ f i y :=
  mul_nonneg (ρ.positive _ _ hy).le (sq_nonneg _)

theorem sobolevMetricIntegrand_fiber (f : C.compatible) (i : P.Index) {y : Fin n → ℝ}
    (hy : y ∈ (C.chart (P.chart i)).target) :
    C.sobolevMetricIntegrand P g ρ f i y=
      ρ.density (P.chart i) y * (P.weight i ((C.chart (P.chart i)).symm y))^2 *
        (g.metricNorm ((C.chart (P.chart i)).symm y) (C.glue f ((C.chart (P.chart i)).symm y)))^2 := by
  rw [sobolevMetricIntegrand,C.sobolevVector_fiber P f i hy,g.metricNorm_smul,
    mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  ring

theorem sobolevMetricIntegrand_comparison (i : P.Index) :
    ∃ c d : ℝ,0 ≤ c ∧ 0 ≤ d ∧ ∀ f : C.compatible,∀ y ∈ C.sobolevCarrier P i,
      C.sobolevMetricIntegrand P g ρ f i y ≤ c*∑ a,‖C.sobolevCoordinate P f i a y‖^2 ∧
      (∑ a,‖C.sobolevCoordinate P f i a y‖^2) ≤ d*C.sobolevMetricIntegrand P g ρ f i y := by
  let K := C.sobolevCarrier P i
  let : CompactSpace K := isCompact_iff_compactSpace.mp (C.sobolevCarrier_compact P i)
  let φ : K → (C.trivialization (P.chart i)).baseSet := fun y ↦
    C.chartBase (P.chart i) ⟨y,C.sobolevCarrier_subset P i y.property⟩
  have hφ : Continuous φ := (C.chartBase_continuous (P.chart i)).comp
    (continuous_subtypeVal.subtype_mk _)
  have hρ : Continuous (fun y : K ↦ ρ.density (P.chart i) y) :=
    continuousOn_iff_continuous_domRestrict.mp ((ρ.continuous (P.chart i)).mono (C.sobolevCarrier_subset P i))
  obtain ⟨c,d,hc,hd,hb⟩ := HermitianCoordinates.density_square_comparison g
    (C.trivialization (P.chart i)) φ (fun y : K ↦ ρ.density (P.chart i) y) hφ hρ
    (fun y ↦ ρ.positive _ _ (C.sobolevCarrier_subset P i y.property))
  exact ⟨c,d,hc,hd,fun f y hy ↦ hb ⟨y,hy⟩ (C.sobolevVector P f i y)⟩

end ANNS.SmoothBundle.CoordinateCover
