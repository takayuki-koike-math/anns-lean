module

public import ANNS.ChapterI.ProperManifoldCurrents
public import ANNS.ChapterI.SingleChartIntegral
public import ANNS.ChapterI.ChartCurrentCohomology

/-! # Intrinsic integration and the actual full-chart LF equivalence

The integration current of the identity map, defined using arbitrary oriented
partitions, is the ordinary integral of the coordinate test form in any full
chart belonging to that oriented cover. Thus the existing intrinsic current
and coordinate comparison use exactly the same integration functional.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Bundle Topology TopologicalSpace MeasureTheory
open scoped ContDiff Manifold Distributions

namespace ANNS.ManifoldPullback
open SmoothBundle ManifoldSimplexCurrents ChartScalarReconstruction

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    {m : ℕ} (b : Module.Basis (Fin m) ℝ E)

theorem identity_coefficient (c : OpenPartialHomeomorph M E)
    (f : SmoothForms (m := m) A) (y : E) :
    coefficient A id b c f y=ManifoldExteriorDerivative.coordinate c (scalarForm A f) y b := by
  simp only [coefficient,form,mfderiv_id,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  rfl

variable [T2Space M] [SigmaCompactSpace M]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    {J : Type*} (c : J → OpenPartialHomeomorph M E)
    (O : OrientedAtlasIntegral.OrientedCover c)

local instance instFullChartIntegralNormed : NormedAddCommGroup
    (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin m)) := inferInstance
local instance instFullChartIntegralComplex : NormedSpace ℂ
    (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin m)) := inferInstance
local instance instFullChartIntegralReal : NormedSpace ℝ
    (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin m)) := inferInstance
local instance instFullChartIntegralFiber : ∀ x,AddCommGroup
    (DualFormBundle.Fiber (E := E) (Trivial M (Fin 1 → ℂ)) (Fin m) x) := fun _ ↦ inferInstance

theorem identityCurrent_eq_chart (K : CompactExhaustion M)
    (f : ManifoldCompactDeRham.Space A K m) (j : J) (hs : (c j).source=univ) :
    properCurrent A id contMDiff_id isProperMap_id b μ c O K f=
      ∫ y in (c j).target,ChartCompactForms.toTest A (c j) (O.smooth j) hs K f y b ∂μ := by
  let L := (A.formCover (Fin m)).sectionCarrier f
  have hf := (A.formCover (Fin m)).sectionCarrier_supported f
  rw [properCurrent_apply A id contMDiff_id isProperMap_id b μ c O K f L hf]
  have hL : preimageCarrier id isProperMap_id L=L := by ext x; rfl
  rw [hL]
  rw [OrientedAtlasIntegral.integral_eq_chart c μ O _ _
    (fun k ↦ coefficient_locallyIntegrable A id contMDiff_id b μ (c k) (O.smooth k) f.val)
    (coefficients_supported_preimage A id b c f.val hf)
    (coefficients_compatible A id b c O f.val) j (by rw [hs]; exact subset_univ _)]
  apply setIntegral_congr_fun (c j).open_target.measurableSet
  intro y hy
  change coefficient A id b (c j) f.val y=toOpenForm (c j) (O.smooth j) A f.val y b
  rw [toOpenForm_apply _ _ _ _ hy,identity_coefficient]

theorem identityCurrent_eq_integral (K : CompactExhaustion M)
    (f : ManifoldCompactDeRham.Space A K m) (j : J) (hs : (c j).source=univ) :
    properCurrent A id contMDiff_id isProperMap_id b μ c O K f=
      ∫ y,ChartCompactForms.toTest A (c j) (O.smooth j) hs K f y b ∂μ := by
  rw [identityCurrent_eq_chart A b μ c O K f j hs]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  rw [(ChartCompactForms.toTest A (c j) (O.smooth j) hs K f).zero_on_compl hy]
  rfl

theorem chartCurrent_identity (K : CompactExhaustion M) (j : J)
    (hs : (c j).source=univ)
    (η : CompactDeRham.Space (F := ℂ) (targetOpen (c j)) m) :
    ManifoldCurrents.chartCurrent A (c j) (O.smooth j) hs K m
      (properCurrent A id contMDiff_id isProperMap_id b μ c O K) η=
        ∫ y in (c j).target,η y b ∂μ := by
  rw [ManifoldCurrents.chartCurrent_apply,identityCurrent_eq_chart A b μ c O K _ j hs]
  simp only [ChartCompactForms.equiv_symm_apply,ChartCompactForms.toTest_fromTest]

end ANNS.ManifoldPullback
