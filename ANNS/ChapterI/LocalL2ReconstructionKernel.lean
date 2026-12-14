module

public import ANNS.ChapterI.LocalL2ReconstructionClasses
public import ANNS.ChapterI.CompactL2Kernel
public import ANNS.ChapterI.SobolevOverlapCoordinates

/-! # Coordinate kernels of the actual bundle-section reconstruction

Each pair of square-partition weights has compact support in the genuine
chart overlap. The finite coefficient kernels are bounded L² operators.
Their sum is identified with actual localized reconstructed sections.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
open Set Function Filter Topology Bundle MeasureTheory
open scoped ContDiff Manifold Classical

namespace ANNS.SmoothBundle.CoordinateCover
open CoordinateMeasureChange

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace M] [ChartedSpace E M]
    {r : ℕ} {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)]
    (C : CoordinateCover (E := E) (r := r) B)
    (P : SquareSmoothPartition (E := E) (fun j ↦ (C.chart j).source))
    (μ : Measure E) [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [∀ x,AddCommGroup (B x)]
    [∀ x,Module ℂ (B x)] [VectorBundle ℂ (Fin r → ℂ) B]
    [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)] in
theorem reconstructionTransition_symm (i j : P.Index) :
    ContDiffOn ℝ 1 (C.mixedTransition C (P.chart i) (P.chart j)).symm
      (C.mixedTransition C (P.chart i) (P.chart j)).target := by
  change ContDiffOn ℝ 1 ((C.chart (P.chart i)).symm.trans (C.chart (P.chart j))).symm _
  rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,OpenPartialHomeomorph.symm_symm]
  exact (SmoothChartLocalLp.transition_smooth (C.chart (P.chart j)) (C.chart (P.chart i))
    (C.chart_smooth (P.chart j)) (C.chart_smooth (P.chart i))).of_le (by simp)

def reconstructionKernel (i j : P.Index) (a b : Fin r) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  compactKernelCLM μ (C.mixedTransition C (P.chart i) (P.chart j))
    (C.reconstructionTransition_symm P i j) (C.overlapCarrier_compact C P P i j)
    (C.overlapCarrier_subset C P P i j) (C.overlapMatrix C P P i j a b)
    ((C.overlapMatrix_smooth C P P i j a b).continuousOn.mono (C.overlapCarrier_subset C P P i j))

theorem reconstructionKernel_ae (i j : P.Index) (a b : Fin r) (v : Lp ℂ 2 μ) :
    C.reconstructionKernel P μ i j a b v =ᵐ[μ]
      compactKernelFunction (C.mixedTransition C (P.chart i) (P.chart j))
        (C.overlapCarrier C P P i j) (C.overlapMatrix C P P i j a b) v :=
  compactKernelCLM_ae μ _ _ _ _ _ _ v

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)] in
theorem localize_weightedLocalLift (i j : P.Index) (a : Fin r) (f : Fin r → E → ℂ) :
    C.localizedL2Function P (C.weightedLocalLift P j f) i a=
      ∑ b,compactKernelFunction (C.mixedTransition C (P.chart i) (P.chart j))
        (C.overlapCarrier C P P i j) (C.overlapMatrix C P P i j a b) (f b) := by
  funext y
  rw [Finset.sum_apply]
  let e := C.mixedTransition C (P.chart i) (P.chart j)
  by_cases hyK : y ∈ C.overlapCarrier C P P i j
  · have hy : y ∈ e.source := C.overlapCarrier_subset C P P i j hyK
    have hyi : y ∈ (C.chart (P.chart i)).target := hy.1
    have hyj : e y ∈ (C.chart (P.chart j)).target := (e.mapsTo hy).1
    rw [localizedL2Function,indicator_of_mem hyi,localizedL2Raw,
      C.sectionCoordinate_mixed C (C.weightedLocalLift P j f) (P.chart i) (P.chart j) hy a]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [C.weightedLocalLift_coordinate P j f hyj b,
      C.mixedTransition_inverse C (P.chart i) (P.chart j) hy]
    simp only [compactKernelFunction,indicator_of_mem hyK,overlapMatrix]
    ring
  · simp only [compactKernelFunction,indicator_of_notMem hyK,Finset.sum_const_zero]
    by_cases hyi : y ∈ (C.chart (P.chart i)).target
    · let x := (C.chart (P.chart i)).symm y
      rw [localizedL2Function,indicator_of_mem hyi,localizedL2Raw]
      by_cases hxj : x ∈ tsupport (P.weight j)
      · have hxi : x ∉ tsupport (P.weight i) :=
          fun hx ↦ hyK ⟨x,⟨hx,hxj⟩,(C.chart (P.chart i)).right_inv hyi⟩
        rw [image_eq_zero_of_notMem_tsupport hxi,Complex.ofReal_zero,zero_mul]
      · change (P.weight i x : ℂ) * (C.trivialization (P.chart i)).linearMapAt ℂ x
          (C.weightedLocalLift P j f x) a=0
        rw [C.weightedLocalLift_zero P j f hxj,map_zero]
        exact mul_zero _
    · exact indicator_of_notMem hyi _

end ANNS.SmoothBundle.CoordinateCover
