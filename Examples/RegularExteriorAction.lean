module

import ANNS.ChapterI.BundleWedgeRegular
import ANNS.ChapterI.ManifoldRightWedge

/-! The signed product extends locally integrable bundle forms in every degree. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 250000
open Set Function Topology Bundle MeasureTheory TopologicalSpace ANNS BundleConnection
open scoped ContDiff Manifold

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {r : ℕ} {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,NormedSpace ℂ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) B) {p q k : ℕ}

variable (a : ManifoldExteriorDerivative.Section (E := E) (M := M) p)
    (ha : ∀ j,ContDiffOn ℝ ∞ (ManifoldExteriorDerivative.coordinate (A.chart j) a) (A.chart j).target)

variable (v : Module.Basis (Fin (p+k+q)) ℝ E)
    (b : Primal.Section (E := E) (B := B) k)
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    (hb : ∀ j,LocallyIntegrableOn (A.coefficientCover.formCoordinate b j) (A.chart j).target μ)

variable [Measure.IsAddHaarMeasure μ] [T2Space M] [SigmaCompactSpace M]
    (O : OrientedAtlasIntegral.OrientedCover A.chart) (K : CompactExhaustion M)


example :
    currentAction A a ha K k
      (A.formCurrent (actionRightBasis (p := p) (k := k) (q := q) v) b μ hb O K) =
    A.formCurrent (actionLeftBasis (p := p) (k := k) (q := q) v) (primalWedge a b) μ
      (action_locallyIntegrable A a ha b μ hb) O K :=
  currentAction_regular A a ha v b μ hb O K

#check ManifoldFormMaps.testRightWedge_apply
#check ManifoldFormMaps.currentWedge_anns
