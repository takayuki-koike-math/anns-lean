module

public import ANNS.ChapterI.BundleLocalizedTests
public import ANNS.ChapterI.BundleKernelCurrents
public import ANNS.ChapterI.SingleChartIntegral

/-! # Exact evaluation of a global bundle current on a local test section

Transporting a compactly supported model test through an actual bundle chart
and extending by zero gives precisely the coordinate integral of its pairing
with the dual-density kernel.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology TopologicalSpace Bundle MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.SmoothBundle.CoordinateCover

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    {r : ℕ} {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)]
    (C : CoordinateCover (E := E) (r := r) B)
    (a : C.Index → E → ((Fin r → ℂ) →L[ℂ] ℂ))
    [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (ha : ∀ j,LocallyIntegrableOn (a j) (C.chart j).target μ)
    (hcompat : C.DensityKernelCompatible a) (O : OrientedAtlasIntegral.OrientedCover C.chart)

theorem kernelCurrent_localizedTest (K : CompactExhaustion M) (j : C.Index)
    (φ : E → Fin r → ℂ) (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ)
    (hU : tsupport φ ⊆ (C.chart j).target) :
    C.kernelCurrent a μ ha hcompat O K (C.localizedTest j φ hφ hs hU)=
      ∫ y in (C.chart j).target,a j y (φ y) ∂μ := by
  rw [C.kernelCurrent_apply a μ ha hcompat O K _ (C.localizedCarrier j φ hs hU)
    (C.localizedTest_supported j φ hφ hs hU)]
  rw [OrientedAtlasIntegral.integral_eq_chart C.chart μ O _ _
    (C.kernelValue_locallyIntegrable a μ ha _)
    (C.kernelValue_supported a _ (C.localizedTest_supported j φ hφ hs hU))
    (C.kernelValue_compatible a hcompat _) j (C.localizedCarrier_subset j φ hs hU)]
  apply setIntegral_congr_fun (C.chart j).open_target.measurableSet
  intro y hy
  change a j y (C.coordinateValue (C.localizedTest j φ hφ hs hU).val j y)=a j y (φ y)
  rw [C.localizedTest_coordinate j φ hφ hs hU hy]

theorem kernelCurrent_localizedTest_integral (K : CompactExhaustion M) (j : C.Index)
    (φ : E → Fin r → ℂ) (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ)
    (hU : tsupport φ ⊆ (C.chart j).target) :
    C.kernelCurrent a μ ha hcompat O K (C.localizedTest j φ hφ hs hU)=
      ∫ y,a j y (φ y) ∂μ := by
  rw [C.kernelCurrent_localizedTest a μ ha hcompat O K j φ hφ hs hU]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  have hz : φ y=0 := notMem_support.mp (fun hn ↦ hy (hU (subset_tsupport φ hn)))
  rw [hz,map_zero]

end ANNS.SmoothBundle.CoordinateCover
