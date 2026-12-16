module

public import ANNS.ChapterIII.HardyEvaluationBound
public import ANNS.ChapterIII.RadialSeries
public import Mathlib.MeasureTheory.Function.L2Space

/-! # ANNS III.1, formula (114). Boundary values in L² and convergence of the squared norm -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

namespace ANNS.ChapterIII.Hardy

open Filter Set Metric
open scoped Topology NNReal Classical
open MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate Pointwise
variable {ι : Type} [Fintype ι]

variable {f : W ι → ℂ} {P : FormalMultilinearSeries ℂ (W ι) ℂ} {r ρ : ℝ}

abbrev L2 (ι : Type) [Fintype ι] := ↥(Lp ℂ 2 (area ι))

def traceL (r : ℝ) : C(S ι,ℂ) →L[ℂ] L2 ι :=
  (Real.sqrt (r^(2 * Fintype.card ι - 1)) : ℂ) • ContinuousMap.toLp 2 (area ι) ℂ

theorem traceL_sq (hr : 0 ≤ r) (F : C(S ι,ℂ)) :
    ‖traceL r F‖ ^ 2 = r^(2 * Fintype.card ι - 1) * ∫ z : S ι, ‖F z‖ ^ 2 ∂area ι := by
  rw [traceL,smul_apply,norm_smul,mul_pow,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,Real.sq_sqrt (pow_nonneg hr _)]
  congr 1
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow,← integral_complex_ofReal]
  refine (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (ContinuousMap.toLp 2 (area ι) ℂ F)).symm.trans ?_
  rw [MeasureTheory.ContinuousMap.inner_toLp]
  simp_rw [norm_sq_as_complex]

theorem traceL_energy (hr : 0 ≤ r) (F : C(S ι,ℂ)) (hF : ∀ z, F z = f (r • z.val)) :
    ‖traceL r F‖ ^ 2 = energy r f := by
  rw [traceL_sq hr,energy]
  simp_rw [hF]

theorem tendsto_energy {κ : Type} {l : Filter κ} {F : κ → C(S ι,ℂ)} {G : C(S ι,ℂ)}
    {g : κ → W ι → ℂ} (hr : 0 ≤ r) (h : Tendsto F l (𝓝 G))
    (hF : ∀ k z, F k z = g k (r • z.val)) (hG : ∀ z, G z = f (r • z.val)) :
    Tendsto (fun k ↦ energy r (g k)) l (𝓝 (energy r f)) := by
  simp_rw [← traceL_energy hr G hG,← fun k ↦ traceL_energy hr (F k) (hF k)]
  exact (((traceL r).continuous.tendsto G).comp h).norm.pow 2

theorem radius_bound (hr : 0 ≤ r) {a : ℂ} (ha : ‖a‖ ≤ 1) (z : S ι) :
    a • r • z.val ∈ closedBall (0 : W ι) r := by
  rw [mem_closedBall,dist_zero_right,norm_smul,norm_smul,sphere_norm,mul_one,Real.norm_eq_abs,
    abs_of_nonneg hr]
  exact mul_le_of_le_one_left hr ha

theorem series_boundary (hr : 0 ≤ r) (hf : AnalyticOnNhd ℂ f (closedBall 0 r))
    (hP : HasFPowerSeriesAt f P 0) :
    ∃ (F : C(S ι,ℂ)) (b : ℕ → C(S ι,ℂ)), (∀ z, F z = f (r • z.val)) ∧
      (∀ k z, b k z = block (coefficients P) k (r • z.val)) ∧
      HasSum b F ∧ Summable (fun k ↦ ‖b k‖) := by
  simp_rw [block_coefficients]
  exact PowerSeries.radial_series hP (u := fun z : S ι ↦ r • z.val) (by fun_prop)
    (fun _ ha z ↦ hf _ (radius_bound hr ha z))

theorem formula_114 (hr : 0 ≤ r) (hf : AnalyticOnNhd ℂ f (closedBall 0 r))
    (hP : HasFPowerSeriesAt f P 0) :
    HasSum (fun k ↦ energy r (block (coefficients P) k)) (energy r f) := by
  obtain ⟨F,b,hF,hb,h,_⟩ := series_boundary hr hf hP
  have ht : Tendsto (fun K : Finset ℕ ↦ ∑ k ∈ K, b k) atTop (𝓝 F) := h
  have e := tendsto_energy (g := truncation (coefficients P)) hr ht
    (fun K z ↦ by simp only [ContinuousMap.sum_apply,hb,truncation]) hF
  simp_rw [truncation_energy] at e
  exact e

end ANNS.ChapterIII.Hardy
