module

public import ANNS.ChapterI.GardingStrongEllipticity

/-! # Exact decomposition of the integrated differential expression over a square partition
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

open scoped Bundle
variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,NormedAddCommGroup (B x)] [∀ x,NormedSpace ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (P : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source))
    (g : HermitianMetric.ContinuousMetric (Fin r → ℂ) B)

    {m : ℕ} (Q : C.DifferentialOperator (2*m))

open scoped ComplexConjugate

def sectionAction (ρ : C.PositiveChartDensity) (f : C.compatible) (i : P.Index) : ℂ :=
  chartEnergy (C.energyCoefficients g Q ρ (P.chart i)) (C.extendedWeight P i)
    (fun a y ↦ C.coordinateValue f (P.chart i) y a)

omit [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)] in

theorem sectionAction_eq (ρ : C.PositiveChartDensity) (f : C.compatible) (i : P.Index) :
    conj (C.sectionAction P g Q ρ f i) =
    ∫ y,C.localEnergy P (C.metricBlock g ρ (P.chart i)) i (Q.map f) f y := by
  rw [sectionAction,chartEnergy,← integral_conj]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ (C.chart (P.chart i)).target
  · rw [energyCoefficients,leftProduct_apply,localEnergy,C.localVector_eq P (Q.map f) i hy,
      C.localVector_eq P f i hy,Q.expression _ _ y hy,gramPair,packMatrix_smul,
      extendedWeight,indicator_of_mem hy,map_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [map_mul,starRingEnd_self_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_comm]
  · have hz : C.localVector P f i y = 0 := funext fun _ ↦ indicator_of_notMem hy _
    simp only [localEnergy,hz,gramPair_zero,extendedWeight,indicator_of_notMem hy,zero_mul,
      map_zero,mul_zero,Finset.sum_const_zero]

omit [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)] in

theorem metricAction_sum (ρ : C.PositiveChartDensity) (f : C.compatible) :
    (C.sobolevMetricInner P g ρ (Q.map f) f).re = ∑ i,(C.sectionAction P g Q ρ f i).re := by
  rw [C.metricBlock_integral,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← C.sectionAction_eq P g Q ρ f i,Complex.conj_re]

end ANNS.SmoothBundle.CoordinateCover
