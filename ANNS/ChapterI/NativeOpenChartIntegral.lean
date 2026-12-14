module

public import ANNS.ChapterI.NativeOpenRegularNaturality
public import ANNS.ChapterI.NativeOpenChartContinuity
public import ANNS.ChapterI.NativeOpenChartForms
public import ANNS.ChapterI.RegularCurrentInjection
public import ANNS.ChapterI.SingleChartIntegral

/-! # Intrinsic regular currents agree with the actual local chart integral

The original partition-defined manifold integral becomes the genuine
Euclidean wedge integral on compact tests inside one adapted chart.
This is an equality of the actual integration maps, not a new definition.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle MeasureTheory TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.NativeRegularCurrent
open BundleConnection.Primal ExteriorPairing

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    {r : ℕ} {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,NormedSpace ℂ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) B)
    {p q : ℕ} (b : Module.Basis (Fin p ⊕ Fin q) ℝ E)
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (O : OrientedAtlasIntegral.OrientedCover A.chart)

local instance chartIntegralInst1 (k : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin k)) := inferInstance
local instance chartIntegralInst2 (k : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin k)) := inferInstance
local instance chartIntegralInst3 (k : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin k)) := inferInstance
local instance chartIntegralInst4 (k : ℕ) : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) B (Fin k) x) := fun _ ↦ inferInstance

variable (K : CompactExhaustion M) (U : Opens M)

variable [VectorBundle ℝ (Fin r → ℂ) B] [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)]
    (j : A.Index) (hU : (U : Set M) ⊆ (A.chart j).source)

omit [VectorBundle ℝ (Fin r → ℂ) B] [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)] in
theorem openCurrent_chart (α : Open.Space A U p) (f : BundleConnection.OpenTests A U q) :
    openCurrent A b μ O K U α f=
      OpenEuclideanForms.regularCurrent μ (Open.domain A U j) b (Open.chartToOpen A U j α)
        (BundleConnection.OpenChart.toTest A U j hU f) := by
  let L := (A.formCover (Fin q)).openCarrier U f
  have hLU : (L : Set M) ⊆ U := (A.formCover (Fin q)).openCarrier_inside U f
  have hf : f.val ∈ (A.formCover (Fin q)).supported L := (A.formCover (Fin q)).openCarrier_supported U f
  let β := Open.compactExtension A U L hLU p α
  change openValue A b μ O K U α f=_
  rw [openValue_eq_extension A b μ O K U α f L hLU hf,regularLM_apply A b μ O K β _ L hf]
  change OrientedAtlasIntegral.integral A.chart μ O L
    (A.coefficientCover.pairedFormCoefficients b β.val ((A.formCover (Fin q)).glue f.val))=_
  rw [OrientedAtlasIntegral.integral_eq_chart A.chart μ O L _
    (A.coefficientCover.pairedFormCoefficients_locallyIntegrable b β.val
      ((A.formCover (Fin q)).glue f.val) μ (locallyIntegrable A μ β)
      (fun k ↦ (BundleConnection.coordinate_smooth A f.val k).continuousOn))
    (A.coefficientCover.pairedFormCoefficients_supported b β.val
      ((A.formCover (Fin q)).glue f.val) L hf)
    (A.coefficientCover.pairedFormCoefficients_compatible b β.val ((A.formCover (Fin q)).glue f.val))
    j (hLU.trans hU),OpenEuclideanForms.regularCurrent_apply]
  calc
    _=∫ y in (A.chart j).target,
        ExteriorPairing.wedgeAlgebraic (Open.chartToOpen A U j α y)
          (BundleConnection.OpenChart.toTest A U j hU f y) b ∂μ := by
      apply setIntegral_congr_fun (A.chart j).open_target.measurableSet
      intro y hy
      dsimp only
      by_cases hxL : (A.chart j).symm y ∈ L
      · have hyU : y ∈ Open.domain A U j := ⟨hy,hLU hxL⟩
        change ExteriorPairing.wedgeAlgebraic (coordinate A β.val j y)
          (BundleConnection.coordinate A ((A.formCover (Fin q)).glue f.val) j y) b=_
        rw [Open.chartToOpen_apply A U j α hyU,
          Open.coordinate_congr_at A β.val α.val j y (Open.compactExtension_on A U L hLU p α hxL)]
        change _=ExteriorPairing.wedgeAlgebraic (coordinate A α.val j y)
          (BundleConnection.OpenChart.toOpen A U j f.val y) b
        rw [BundleConnection.OpenChart.toOpen_apply A U j f.val hyU]
      · have hz : BundleConnection.coordinate A ((A.formCover (Fin q)).glue f.val) j y=0 := by
          have hfz : (A.formCover (Fin q)).glue f.val ((A.coefficientCover.chart j).symm y)=0 := hf _ hxL
          unfold BundleConnection.coordinate SmoothBundle.CoordinateCover.dualFormCoordinate
          rw [hfz]
          rfl
        have hz' : BundleConnection.OpenChart.toTest A U j hU f y=0 := by
          change BundleConnection.OpenChart.toOpen A U j f.val y=0
          by_cases hyU : y ∈ Open.domain A U j
          · rw [BundleConnection.OpenChart.toOpen_apply A U j f.val hyU,hz]
          · exact OpenEuclideanForms.apply_notMem _ _ hyU
        change ExteriorPairing.wedgeAlgebraic _
          (BundleConnection.coordinate A ((A.formCover (Fin q)).glue f.val) j y) b=_
        rw [hz,hz',← ExteriorPairing.coefficient_eq_wedge,← ExteriorPairing.coefficient_eq_wedge,map_zero,map_zero]
    _=_ := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      change ExteriorPairing.wedgeAlgebraic (Open.chartToOpen A U j α y)
        (BundleConnection.OpenChart.toTest A U j hU f y) b=0
      rw [(BundleConnection.OpenChart.toTest A U j hU f).zero_on_compl
        (fun h ↦ hy h.1),← ExteriorPairing.coefficient_eq_wedge]
      exact map_zero _

include hU in
theorem openCurrent_chart_injective :
    Injective (openCurrent (p := p) (q := q) A b μ O K U) := by
  intro α β h
  apply (Open.chartEquiv A U j hU p).injective
  change Open.chartToOpen A U j α=Open.chartToOpen A U j β
  apply OpenEuclideanForms.regularCurrent_injective μ (Open.domain A U j) b
  apply ContinuousLinearMap.ext
  intro η
  have he := congrArg (fun T : StrongDual ℂ (BundleConnection.OpenTests A U q) ↦
    T ((BundleConnection.OpenChart.testContinuousEquiv A U j hU).symm η)) h
  rw [openCurrent_chart A b μ O K U j hU,openCurrent_chart A b μ O K U j hU] at he
  change OpenEuclideanForms.regularCurrent μ (Open.domain A U j) b (Open.chartToOpen A U j α)
      ((BundleConnection.OpenChart.testContinuousEquiv A U j hU)
        ((BundleConnection.OpenChart.testContinuousEquiv A U j hU).symm η))=
    OpenEuclideanForms.regularCurrent μ (Open.domain A U j) b (Open.chartToOpen A U j β)
      ((BundleConnection.OpenChart.testContinuousEquiv A U j hU)
        ((BundleConnection.OpenChart.testContinuousEquiv A U j hU).symm η)) at he
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using he

omit j hU in
theorem openCurrent_injective :
    Injective (openCurrent (p := p) (q := q) A b μ O K U) := by
  intro α β h
  apply Open.ext A
  intro x hx
  obtain ⟨j,hj⟩ := A.modelCover.covers x
  let V : Opens M := U ⊓ ⟨(A.chart j).source,(A.chart j).open_source⟩
  have hVU : V ≤ U := inf_le_left
  have hVj : (V : Set M) ⊆ (A.chart j).source := fun _ hy ↦ hy.2
  have hVx : x ∈ V := ⟨hx,hj⟩
  have he : Open.restriction A V U hVU α=Open.restriction A V U hVU β := by
    apply openCurrent_chart_injective A b μ O K V j hVj
    rw [openCurrent_restriction,openCurrent_restriction,h]
  have hxEq := congrArg (fun η : Open.Space A V p ↦ η.val x) he
  simpa only [Open.restriction_apply A V U hVU _ hVx] using hxEq

omit U j hU in
theorem regularLM_injective : Injective (regularLM (p := p) (q := q) A b μ O K) := by
  intro α β h
  apply (Open.globalEquiv A p).symm.injective
  apply openCurrent_injective A b μ O K ⊤
  rw [openCurrent_top,openCurrent_top]
  change (regularLM A b μ O K α).comp ((A.formCover (Fin q)).openTopEquiv K).toContinuousLinearMap=
    (regularLM A b μ O K β).comp ((A.formCover (Fin q)).openTopEquiv K).toContinuousLinearMap
  rw [h]

end ANNS.NativeRegularCurrent
