module

public import ANNS.ChapterI.EllipticChartVolume

/-! # Integrate a scalar function in any chart of a possibly noncompact manifold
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

open RiemannianDensity
open scoped Bundle
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)]
    [MeasurableSpace M] [BorelSpace M]
    {s : Set M} {c d : OpenPartialHomeomorph M (Chart n)}

variable {μ : Measure M} (hμ : IsRiemannianVolume n μ)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,Fin n → ℝ) ∞ M)

include hμ hc in
theorem IsRiemannianVolume.restrict_chart :
    μ.restrict c.source = chartVolume c := by
  ext s hs
  rw [Measure.restrict_apply hs,hμ c hc _ (hs.inter c.open_source.measurableSet) inter_subset_right,
    chartVolume_apply hs]
  have he : inChart c (s ∩ c.source) = inChart c s :=
    Set.ext fun _ ↦ ⟨fun h ↦ ⟨h.1.1,h.2⟩,fun h ↦ ⟨⟨h.1,c.map_target h.2⟩,h.2⟩⟩
  rw [he]

variable [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] [SigmaCompactSpace M]
    [IsContinuousRiemannianBundle (Fin n → ℝ) (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)]

include hμ hc in
theorem IsRiemannianVolume.chart_integral
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [SecondCountableTopology F]
    {f : M → F} (hf : ContinuousOn f c.source) :
    (∫ p in c.source,f p ∂μ) =
    ∫ y in c.target,coordinateDensity c y • f (c.symm y) := by
  have h := canonicalDensity_data c hc
  have hm := (h.1.aemeasurable (μ := volume) c.open_target.measurableSet).ennreal_ofReal
  have ha := hf.aestronglyMeasurable (μ := μ) c.open_source.measurableSet
  rw [hμ.restrict_chart hc,chartVolume] at ha ⊢
  rw [integral_map chartWeight_measurable ha,chartWeight,
    integral_withDensity_eq_integral_toReal_smul₀ hm
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  apply setIntegral_congr_fun c.open_target.measurableSet
  intro y hy
  dsimp only
  rw [ENNReal.toReal_ofReal (h.2 y hy).le]

end ANNS.SmoothBundle.CoordinateCover
