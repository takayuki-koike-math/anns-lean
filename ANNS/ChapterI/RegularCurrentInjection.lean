module

public import ANNS.ChapterI.OpenRegularCurrents
public import ANNS.ChapterI.LocalFormCurrentInjection
public import ANNS.ChapterI.FlatRegularCurrents

/-! # I.8.52-53: the regular-current map is an actual injection

The existing vector-valued fundamental lemma proves almost-everywhere
vanishing. Smoothness and positivity on open sets upgrade this to actual
vanishing. The native flat-bundle assertion follows through the proved
surjective LF test equivalence, not an assumed separating pairing.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function Topology TopologicalSpace MeasureTheory Bundle
open scoped ContDiff Manifold Distributions

namespace ANNS.OpenEuclideanForms

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ F] [FiniteDimensional ℂ F]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsLocallyFiniteMeasure μ] [Measure.IsOpenPosMeasure μ]
    {p q : ℕ} (U : Opens E) (b : Module.Basis (Fin p ⊕ Fin q) ℝ E)

theorem regularCurrent_eq_zero (α : Space (F := F) U p) (hα : regularCurrent μ U b α=0) : α=0 := by
  let := FiniteDimensional.completeSpace ℂ F
  have hae := ExteriorPairing.formCurrent_ae_zero_of_eq_zero b μ U α.val
    ((smooth U α).continuousOn.locallyIntegrableOn U.isOpen.measurableSet) hα
  have H := Measure.eqOn_open_of_ae_eq hae U.isOpen (smooth U α).continuousOn continuousOn_const
  apply ext_of_eqOn U
  exact H

theorem regularCurrent_injective : Injective (regularCurrent (F := F) μ U b) := by
  apply (regularCurrentLM (F := F) μ U b).ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  exact regularCurrent_eq_zero μ U b

end ANNS.OpenEuclideanForms

namespace ANNS.CousinData.Cocycle
open ChartScalarReconstruction

variable {ι M G : Type*} {n r : ℕ} [TopologicalSpace M]
    [ChartedSpace (Fin n → ℝ) M] [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M]
    [SimplyConnectedSpace M] [LocallyPathConnectedSpace M] [Group G] [TopologicalSpace G]
    [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)] [ContinuousSMul G (Fin r → ℂ)]
    (c : Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (a : OpenPartialHomeomorph M (Fin n → ℝ))
    (ha : a ∈ IsManifold.maximalAtlas 𝓘(ℝ,Fin n → ℝ) ∞ M)
    (hs : a.source=univ) (K : CompactExhaustion M) {p q : ℕ}

theorem flatRegularCurrent_injective (b : Module.Basis (Fin p ⊕ Fin q) ℝ (Fin n → ℝ)) :
    Injective (c.flatRegularCurrent hc A a ha hs K b) := by
  intro α β heq
  apply (c.flatPrimalOpenEquiv hc A a ha hs).injective
  apply OpenEuclideanForms.regularCurrent_injective volume (targetOpen a) b
  apply ContinuousLinearMap.ext
  intro η
  rw [show c.flatPrimalOpenEquiv hc A a ha hs α=c.flatPrimalToOpen hc A a ha α from rfl,
    show c.flatPrimalOpenEquiv hc A a ha hs β=c.flatPrimalToOpen hc A a ha β from rfl]
  have H := congrArg (fun T : StrongDual ℂ (FlatBundleCurrents.Tests A K q) ↦
    T ((c.flatTestContinuousEquiv hc A a ha hs K).symm η)) heq
  change OpenEuclideanForms.regularCurrent volume (targetOpen a) b (c.flatPrimalToOpen hc A a ha α)
      (c.flatTestContinuousEquiv hc A a ha hs K ((c.flatTestContinuousEquiv hc A a ha hs K).symm η))=
    OpenEuclideanForms.regularCurrent volume (targetOpen a) b (c.flatPrimalToOpen hc A a ha β)
      (c.flatTestContinuousEquiv hc A a ha hs K ((c.flatTestContinuousEquiv hc A a ha hs K).symm η)) at H
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using H

end ANNS.CousinData.Cocycle
