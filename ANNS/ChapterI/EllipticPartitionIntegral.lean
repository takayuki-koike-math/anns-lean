module

public import ANNS.ChapterI.EllipticPartitionMeasure

/-! # The integral for the global measure as a sum of carrier integrals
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

variable [MeasurableSpace M] [BorelSpace M]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [SecondCountableTopology Y]

theorem localVolume_integral (i : P.Index) {f : M → Y} (hf : Continuous f) :
    (∫ p,f p ∂(C.localVolume P ρ i).map (C.chart (P.chart i)).symm) =
    ∫ y in C.sobolevCarrier P i,C.volumeFactor P ρ i y • f ((C.chart (P.chart i)).symm y) := by
  have hm := ((C.volumeFactor_continuous P ρ i).aemeasurable (μ := volume)
    (C.sobolevCarrier_compact P i).measurableSet).ennreal_ofReal
  rw [integral_map (C.volume_symm_measurable P ρ i) hf.aestronglyMeasurable,
    localVolume,integral_withDensity_eq_integral_toReal_smul₀ hm
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  apply setIntegral_congr_fun (C.sobolevCarrier_compact P i).measurableSet
  intro y hy
  dsimp only
  rw [ENNReal.toReal_ofReal (C.volumeFactor_nonneg P ρ i y hy)]

theorem partitionVolume_integral [CompactSpace M] {f : M → Y} (hf : Continuous f) :
    (∫ p,f p ∂C.partitionVolume P ρ) =
    ∑ i : P.Index, ∫ y in C.sobolevCarrier P i,
      C.volumeFactor P ρ i y • f ((C.chart (P.chart i)).symm y) := by
  have hi (i : P.Index) : Integrable f
      ((C.localVolume P ρ i).map (C.chart (P.chart i)).symm) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [partitionVolume,integral_finsetSum_measure (fun i _ ↦ hi i)]
  exact Finset.sum_congr rfl fun i _ ↦ C.localVolume_integral P ρ i hf

end ANNS.SmoothBundle.CoordinateCover
