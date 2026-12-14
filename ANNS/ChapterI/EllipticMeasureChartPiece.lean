module

public import ANNS.ChapterI.EllipticPartitionMeasure
public import ANNS.ChapterI.VolumeChartSets

/-! # Single partition summand on measurable sets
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

open RiemannianDensity
open scoped Bundle
variable [MeasurableSpace M] [BorelSpace M] {s : Set M}

omit [MeasurableSpace M] [BorelSpace M] in
theorem volumeFactor_zero (i : P.Index) {y : Chart n}
    (hy : y ∈ (C.chart (P.chart i)).target) (hn : y ∉ C.sobolevCarrier P i) :
    C.volumeFactor P ρ i y = 0 := by
  have hh : (C.chart (P.chart i)).symm y ∉ tsupport (P.weight i) :=
    fun hx ↦ hn ⟨_,hx,(C.chart _).right_inv hy⟩
  simp [volumeFactor,image_eq_zero_of_notMem_tsupport hh]

theorem partition_piece (i : P.Index) (hs : MeasurableSet s) :
    (C.localVolume P ρ i).map (C.chart (P.chart i)).symm s =
    ∫⁻ y in inChart (C.chart (P.chart i)) s,ENNReal.ofReal (C.volumeFactor P ρ i y) := by
  have hc := (C.sobolevCarrier_compact P i).measurableSet
  have he : (C.chart (P.chart i)).symm ⁻¹' s ∩ C.sobolevCarrier P i =
      inChart (C.chart (P.chart i)) s ∩ C.sobolevCarrier P i := by
    rw [inChart,inter_assoc,inter_eq_self_of_subset_right (C.sobolevCarrier_subset P i)]
  rw [Measure.map_apply_of_aemeasurable (C.volume_symm_measurable P ρ i) hs,localVolume,
    withDensity_apply',Measure.restrict_restrict' hc,he]
  exact restrict_lintegral _ (inChart_measurable _ hs) hc (fun _ hy ↦ C.volumeFactor_zero P ρ i hy.2)

end ANNS.SmoothBundle.CoordinateCover
