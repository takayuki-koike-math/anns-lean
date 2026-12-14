module

public import ANNS.ChapterI.SobolevZeroFormula

/-! # Actual metric integral and chart Sobolev norm are equivalent

This is the compact-support localization step in ANNS §I.8.6. Inverse
trivializations, the Hermitian form, and positive chart densities occur in
the integrals themselves. No norm-equivalence hypothesis is supplied.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function Filter Topology Bundle MeasureTheory
open scoped ContDiff Manifold Classical

namespace ANNS.SmoothBundle.CoordinateCover

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,NormedAddCommGroup (B x)] [∀ x,NormedSpace ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (P : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source))
    (g : HermitianMetric.ContinuousMetric (Fin r → ℂ) B) (ρ : C.PositiveChartDensity)

def sobolevMetricLocalEnergy (f : C.compatible) (i : P.Index) : ℝ :=
  ∫ y in C.sobolevCarrier P i,C.sobolevMetricIntegrand P g ρ f i y

theorem sobolevMetricIntegrand_integrable (f : C.compatible) (i : P.Index) :
    IntegrableOn (C.sobolevMetricIntegrand P g ρ f i) (C.sobolevCarrier P i) :=
  ((C.sobolevMetricIntegrand_continuousOn P g ρ f i).mono
    (C.sobolevCarrier_subset P i)).integrableOn_compact (C.sobolevCarrier_compact P i)

theorem sobolevMetricLocalEnergy_nonneg (f : C.compatible) (i : P.Index) :
    0 ≤ C.sobolevMetricLocalEnergy P g ρ f i := by
  apply setIntegral_nonneg (C.sobolevCarrier_compact P i).measurableSet
  intro y hy
  exact C.sobolevMetricIntegrand_nonneg P g ρ f i (C.sobolevCarrier_subset P i hy)

theorem sobolevMetricLocalEnergy_comparison (i : P.Index) :
    ∃ c d : ℝ,0 ≤ c ∧ 0 ≤ d ∧ ∀ f : C.compatible,
      C.sobolevMetricLocalEnergy P g ρ f i ≤ c*C.sobolevCoordinateEnergy P f i ∧
      C.sobolevCoordinateEnergy P f i ≤ d*C.sobolevMetricLocalEnergy P g ρ f i := by
  obtain ⟨c,d,hc,hd,hb⟩ := C.sobolevMetricIntegrand_comparison P g ρ i
  refine ⟨c,d,hc,hd,?_⟩
  intro f
  have hi := C.sobolevMetricIntegrand_integrable P g ρ f i
  have hj : IntegrableOn (fun y ↦ ∑ a : Fin r,‖C.sobolevCoordinate P f i a y‖^2)
      (C.sobolevCarrier P i) :=
    ((continuous_finsetSum _ (fun a _ ↦ (C.sobolevCoordinate_smooth P f i a).continuous.norm.pow 2)).continuousOn).integrableOn_compact
      (C.sobolevCarrier_compact P i)
  constructor
  · change (∫ y in _,_) ≤ c*(∫ y in _,_)
    rw [← integral_const_mul]
    exact setIntegral_mono_on hi (hj.const_mul c) (C.sobolevCarrier_compact P i).measurableSet
      (fun y hy ↦ (hb f y hy).1)
  · change (∫ y in _,_) ≤ d*(∫ y in _,_)
    rw [← integral_const_mul]
    exact setIntegral_mono_on hj (hi.const_mul d) (C.sobolevCarrier_compact P i).measurableSet
      (fun y hy ↦ (hb f y hy).2)

def sobolevMetricEnergy (f : C.compatible) : ℝ := ∑ i : P.Index,C.sobolevMetricLocalEnergy P g ρ f i

theorem sobolevMetricEnergy_nonneg (f : C.compatible) : 0 ≤ C.sobolevMetricEnergy P g ρ f :=
  Finset.sum_nonneg (fun i _ ↦ C.sobolevMetricLocalEnergy_nonneg P g ρ f i)

theorem sobolevMetricEnergy_comparison :
    ∃ c d : ℝ,0 ≤ c ∧ 0 ≤ d ∧ ∀ f : C.compatible,
      C.sobolevMetricEnergy P g ρ f ≤ c*‖C.sobolevInclusion P 0 f‖^2 ∧
      ‖C.sobolevInclusion P 0 f‖^2 ≤ d*C.sobolevMetricEnergy P g ρ f := by
  choose c d hc hd hb using C.sobolevMetricLocalEnergy_comparison P g ρ
  refine ⟨∑ i,c i,∑ i,d i,Finset.sum_nonneg (fun i _ ↦ hc i),Finset.sum_nonneg (fun i _ ↦ hd i),?_⟩
  intro f
  rw [C.sobolev_norm_zero_sq_energy P f]
  constructor
  · calc
      _ ≤ ∑ i : P.Index,c i*C.sobolevCoordinateEnergy P f i := Finset.sum_le_sum (fun i _ ↦ (hb i f).1)
      _ ≤ ∑ i : P.Index,(∑ j,c j)*C.sobolevCoordinateEnergy P f i := Finset.sum_le_sum (fun i _ ↦
        mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun j _ ↦ hc j) (Finset.mem_univ i))
          (C.sobolevCoordinateEnergy_nonneg P f i))
      _ = _ := (Finset.mul_sum _ _ _).symm
  · calc
      _ ≤ ∑ i : P.Index,d i*C.sobolevMetricLocalEnergy P g ρ f i := Finset.sum_le_sum (fun i _ ↦ (hb i f).2)
      _ ≤ ∑ i : P.Index,(∑ j,d j)*C.sobolevMetricLocalEnergy P g ρ f i := Finset.sum_le_sum (fun i _ ↦
        mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun j _ ↦ hd j) (Finset.mem_univ i))
          (C.sobolevMetricLocalEnergy_nonneg P g ρ f i))
      _ = _ := (Finset.mul_sum _ _ _).symm

def sobolevMetricNorm (f : C.compatible) : ℝ := Real.sqrt (C.sobolevMetricEnergy P g ρ f)

theorem sobolevMetricNorm_comparison :
    ∃ c d : ℝ,0 ≤ c ∧ 0 ≤ d ∧ ∀ f : C.compatible,
      C.sobolevMetricNorm P g ρ f ≤ c*‖C.sobolevInclusion P 0 f‖ ∧
      ‖C.sobolevInclusion P 0 f‖ ≤ d*C.sobolevMetricNorm P g ρ f := by
  obtain ⟨c,d,hc,hd,hb⟩ := C.sobolevMetricEnergy_comparison P g ρ
  refine ⟨Real.sqrt c,Real.sqrt d,Real.sqrt_nonneg _,Real.sqrt_nonneg _,?_⟩
  intro f
  have hE := C.sobolevMetricEnergy_nonneg P g ρ f
  constructor
  · apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    simpa only [sobolevMetricNorm,Real.sq_sqrt hE,mul_pow,Real.sq_sqrt hc] using (hb f).1
  · apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
    simpa only [sobolevMetricNorm,mul_pow,Real.sq_sqrt hd,Real.sq_sqrt hE] using (hb f).2

end ANNS.SmoothBundle.CoordinateCover
