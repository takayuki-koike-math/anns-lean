module

public import ANNS.ChapterI.WirtingerMollifierConvergence
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution

/-! # A concrete normalized smooth approximate identity

Mathlib's bump with outer radius 2^(-n) is normalized by its actual Haar
integral. All kernel hypotheses are proved. Thus compactly supported L2
functions have an explicit sequence of compact smooth convolutions, with
simultaneous convergence of every supplied weak d-bar derivative.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology MeasureTheory
open scoped ContDiff SchwartzMap

namespace ANNS.ConcreteMollifiers

def radius (k : ℕ) : ℝ := (1/2)^k

theorem radius_pos (k : ℕ) : 0 < radius k := pow_pos (by norm_num) k

theorem radius_tendsto : Tendsto radius atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

def bump (k : ℕ) : ContDiffBump (0 : E) where
  rIn := radius k/2
  rOut := radius k
  rIn_pos := div_pos (radius_pos k) (by norm_num)
  rIn_lt_rOut := by have := radius_pos k; linarith

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

def kernel (k : ℕ) : E → ℝ := (bump E k).normed μ

omit [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem smooth (k : ℕ) : ContDiff ℝ ∞ (kernel E μ k) := (bump E k).contDiff_normed

theorem compact (k : ℕ) : HasCompactSupport (kernel E μ k) := (bump E k).hasCompactSupport_normed

omit [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem nonneg (k : ℕ) (x : E) : 0 ≤ kernel E μ k x := (bump E k).nonneg_normed x

theorem mass (k : ℕ) : ∫ x,kernel E μ k x ∂μ=1 := (bump E k).integral_normed

theorem support_bound (k : ℕ) (x : E) (hx : kernel E μ k x ≠ 0) : ‖x‖ ≤ radius k := by
  have h : x ∈ Function.support ((bump E k).normed μ) := hx
  rw [(bump E k).support_normed_eq] at h
  exact (by simpa only [Metric.mem_ball,dist_zero_right,bump] using h : ‖x‖ < radius k).le

theorem l2_tendsto (u : Lp ℂ 2 μ) :
    Tendsto (fun k ↦ EuclideanMollifiers.mollify μ (kernel E μ k) u) atTop (𝓝 u) :=
  EuclideanMollifiers.mollify_tendsto μ (kernel E μ) (fun k ↦ (smooth E μ k).continuous)
    (compact E μ) (nonneg E μ) (mass E μ) atTop radius radius_tendsto (support_bound E μ) u

def sequence {f : E → ℂ} (hf : MemLp f 2 μ) (hk : HasCompactSupport f) (k : ℕ) : 𝓢(E,ℂ) :=
  PointwiseMollifiers.schwartz μ (smooth E μ k) (compact E μ k) hf hk

theorem sequence_apply {f : E → ℂ} (hf : MemLp f 2 μ) (hk : HasCompactSupport f)
    (k : ℕ) (x : E) : sequence E μ hf hk k x=∫ y,kernel E μ k y • f (x-y) ∂μ := rfl

theorem sequence_tendsto {f : E → ℂ} (hf : MemLp f 2 μ) (hk : HasCompactSupport f) :
    Tendsto (fun k ↦ (sequence E μ hf hk k).toLp 2 μ) atTop (𝓝 (hf.toLp f)) := by
  have he (k : ℕ) : (sequence E μ hf hk k).toLp 2 μ=
      EuclideanMollifiers.mollify μ (kernel E μ k) (hf.toLp f) :=
    (PointwiseMollifiers.mollify_eq_schwartz μ (smooth E μ k) (compact E μ k) hf hk).symm
  simp_rw [he]
  exact l2_tendsto E μ _

end ANNS.ConcreteMollifiers

namespace ANNS.WirtingerMollifiers
open WeakWirtinger ConcreteMollifiers

theorem concrete_dbar_tendsto {n : ℕ} {f : Space n → ℂ}
    (hf : MemLp f 2 volume) (hk : HasCompactSupport f)
    (g : Fin n → Lp ℂ 2 (volume : Measure (Space n)))
    (hg : ∀ j,(hf.toLp f,g j) ∈ (dbar j).graph) :
    Tendsto (fun k ↦ ((sequence (Space n) volume hf hk k).toLp 2 volume,
      fun j ↦ (derivative j (sequence (Space n) volume hf hk k)).toLp 2 volume))
      atTop (𝓝 (hf.toLp f,g)) :=
  convolution_dbar_tendsto (kernel (Space n) volume) (smooth (Space n) volume)
    (compact (Space n) volume) (nonneg (Space n) volume) (mass (Space n) volume)
    atTop radius radius_tendsto (support_bound (Space n) volume) hf hk g hg

end ANNS.WirtingerMollifiers
