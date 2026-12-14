module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # I.8.24: a smooth positive change of weight changes L² on a noncompact base

On the trivial complex line over R, changing the squared fiber norm from
|z|² to exp(-x²)|z|² changes membership of the smooth constant section 1.
The weighted L² space is the actual Lp space for the corresponding density.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped ContDiff ENNReal

namespace ANNS.WeightedL2

def weight (x : ℝ) : ℝ := Real.exp (-(x^2))

theorem weight_pos (x : ℝ) : 0 < weight x := Real.exp_pos _

theorem weight_smooth : ContDiff ℝ ∞ weight := by unfold weight; fun_prop

theorem weight_integrable : Integrable weight := by
  change Integrable (fun x : ℝ ↦ Real.exp (-(x^2)))
  simpa only [neg_one_mul] using (integrable_exp_neg_mul_sq (b := 1) zero_lt_one)

def weightedVolume : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (weight x))

instance weightedVolume_finite : IsFiniteMeasure weightedVolume :=
  isFiniteMeasure_withDensity ((lintegral_ofReal_ne_top_iff_integrable
    weight_integrable.aestronglyMeasurable (ae_of_all _ (fun x ↦ (weight_pos x).le))).mpr
      weight_integrable)

theorem constant_mem_weightedL2 : MemLp (fun _ : ℝ ↦ (1 : ℂ)) 2 weightedVolume := memLp_const 1

theorem constant_not_mem_L2 : ¬ MemLp (fun _ : ℝ ↦ (1 : ℂ)) 2 volume := by
  rw [memLp_const_iff (by norm_num) (by simp)]
  simp

theorem weightedL2_ne_L2 :
    {f : ℝ → ℂ | MemLp f 2 weightedVolume} ≠ {f : ℝ → ℂ | MemLp f 2 volume} := by
  intro he
  have h : (fun _ : ℝ ↦ (1 : ℂ)) ∈ {f : ℝ → ℂ | MemLp f 2 weightedVolume} :=
    constant_mem_weightedL2
  rw [he] at h
  exact constant_not_mem_L2 h

theorem constant_weighted_energy_integrable :
    Integrable (fun x : ℝ ↦ weight x * ‖(1 : ℂ)‖^2) := by
  simpa using weight_integrable

theorem constant_energy_not_integrable :
    ¬ Integrable (fun _ : ℝ ↦ ‖(1 : ℂ)‖^2) := by
  simp only [norm_one,one_pow]
  intro h
  have hi := (integrable_const_iff_isFiniteMeasure (by norm_num : (1 : ℝ) ≠ 0)).mp h
  have := hi.measure_univ_lt_top
  simp at this

end ANNS.WeightedL2
