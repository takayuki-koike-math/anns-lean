module

public import ANNS.ChapterI.EllipticGramFormula
public import ANNS.ChapterI.SobolevMetricCoordinates

/-! # A finite Borel measure from a partition and positive local densities

Each summand is a genuine pushforward. All functions need only be regular on the compact carrier.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.SmoothBundle.CoordinateCover
open ANNS.SmoothFields ANNS.SmoothPartials ANNS.EllipticLocal CoordinatePDE

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (P : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source))
    (ρ : C.PositiveChartDensity)

def volumeFactor (i : P.Index) (y : Chart n) : ℝ :=
  ρ.density (P.chart i) y * P.weight i ((C.chart (P.chart i)).symm y) ^ 2

theorem volumeFactor_continuous (i : P.Index) :
    ContinuousOn (C.volumeFactor P ρ i) (C.sobolevCarrier P i) :=
  ((ρ.continuous _).mul (((P.weight i).property.continuous.comp_continuousOn
    (C.chart (P.chart i)).continuousOn_symm).pow 2)).mono (C.sobolevCarrier_subset P i)

theorem volumeFactor_nonneg (i : P.Index) (y) (hy : y ∈ C.sobolevCarrier P i) :
    0 ≤ C.volumeFactor P ρ i y :=
  mul_nonneg (ρ.positive _ _ (C.sobolevCarrier_subset P i hy)).le (sq_nonneg _)

def localVolume (i : P.Index) : Measure (Chart n) :=
  (volume.restrict (C.sobolevCarrier P i)).withDensity
    (fun y ↦ ENNReal.ofReal (C.volumeFactor P ρ i y))

instance localVolume_finite (i : P.Index) : IsFiniteMeasure (C.localVolume P ρ i) where
  measure_univ_lt_top := by
    rw [localVolume,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    have h : IntegrableOn (C.volumeFactor P ρ i) (C.sobolevCarrier P i) :=
      (C.volumeFactor_continuous P ρ i).integrableOn_compact (C.sobolevCarrier_compact P i)
    refine lt_of_le_of_lt (lintegral_mono ?_) h.hasFiniteIntegral
    intro x
    dsimp only
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)

variable [MeasurableSpace M] [BorelSpace M]

def partitionVolume : Measure M :=
  ∑ i : P.Index, (C.localVolume P ρ i).map (C.chart (P.chart i)).symm

instance partitionVolume_finite : IsFiniteMeasure (C.partitionVolume P ρ) := by
  unfold partitionVolume
  infer_instance

theorem volume_symm_measurable (i : P.Index) :
    AEMeasurable (C.chart (P.chart i)).symm (C.localVolume P ρ i) :=
  (((C.chart _).continuousOn_symm.mono (C.sobolevCarrier_subset P i)).aemeasurable
    (C.sobolevCarrier_compact P i).measurableSet).mono_ac (withDensity_absolutelyContinuous _ _)

end ANNS.SmoothBundle.CoordinateCover
