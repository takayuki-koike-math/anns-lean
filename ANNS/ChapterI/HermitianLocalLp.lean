module

public import ANNS.ChapterI.HermitianNormComparison
public import ANNS.ChapterI.LocallyLp

/-! # Metric independence of local Lp for actual measurable bundle sections

The local comparison constants are proved from the continuous positive-definite
metrics. This is the metric-independence part of ANNS I.8.15, for any fixed base
measure and all exponents, including infinity.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology Bundle MeasureTheory
open scoped Bundle ENNReal

namespace ANNS.HermitianMetric.ContinuousMetric

variable {X F : Type*} {E : X → Type*}
    [∀ x,NormedAddCommGroup (E x)] [∀ x,NormedSpace ℂ (E x)]
    [TopologicalSpace (TotalSpace F E)] [MeasurableSpace (TotalSpace F E)]
    [BorelSpace (TotalSpace F E)] [MeasurableSpace X]
    (g : ContinuousMetric F E) {μ : Measure X} {U : Set X} (s : ∀ x,E x)

theorem metricNorm_aestronglyMeasurable
    (hs : AEMeasurable (fun x ↦ (⟨x,s x⟩ : TotalSpace F E)) (μ.restrict U)) :
    AEStronglyMeasurable (fun x ↦ g.metricNorm x (s x)) (μ.restrict U) :=
  (g.metricNorm_continuous.measurable.comp_aemeasurable hs).aestronglyMeasurable

variable [TopologicalSpace X] [OpensMeasurableSpace X]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiberBundle F E] [VectorBundle ℂ F E]
    [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F]

/-- I.8.15: local Lp of a measurable section does not depend on its Hermitian metric. -/
theorem localLp_metricNorm_iff (h : ContinuousMetric F E) (p : ℝ≥0∞)
    (hs : AEMeasurable (fun x ↦ (⟨x,s x⟩ : TotalSpace F E)) (μ.restrict U)) :
    LocalLp.On (fun x ↦ g.metricNorm x (s x)) p μ U ↔
      LocalLp.On (fun x ↦ h.metricNorm x (s x)) p μ U := by
  suffices hh : ∀ a b : ContinuousMetric F E,
      LocalLp.On (fun x ↦ a.metricNorm x (s x)) p μ U →
        LocalLp.On (fun x ↦ b.metricNorm x (s x)) p μ U from
    ⟨hh g h,hh h g⟩
  intro a b ha
  apply ha.of_local_pointwise_bound (b.metricNorm_aestronglyMeasurable s hs)
  intro x _
  obtain ⟨W,ho,hx,c,_,hc⟩ := b.metricNorm_locally_le a x
  refine ⟨W,ho,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hx),c,?_⟩
  intro y hy
  simpa only [Real.norm_eq_abs,abs_of_nonneg (a.metricNorm_nonneg y (s y)),
    abs_of_nonneg (b.metricNorm_nonneg y (s y))] using hc y hy (s y)

end ANNS.HermitianMetric.ContinuousMetric
