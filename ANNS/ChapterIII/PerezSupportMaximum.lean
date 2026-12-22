module

public import ANNS.ChapterIII.PerezRadialPath
public import Mathlib.Analysis.Complex.Poisson
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # ANNS III.3.29. The maximum principle with a.e. radial bounds

An elementary application of the Poisson formula. The excess over a given
bound vanishes in mean by dominated convergence. At any fixed interior point
the kernel is bounded uniformly as the radius tends to one.
-/

@[expose] public section
noncomputable section
open Set Metric Filter MeasureTheory Function Real
open scoped Topology

namespace ANNS.ChapterIII.Dynamics.Perez
namespace Gap

variable {f : ℂ → ℂ} {w : ℂ} {r C : ℝ}

def excess (f : ℂ → ℂ) (C : ℝ) (z : ℂ) : ℝ := max (‖f z‖ - C) 0

theorem ker_mean (hw : w ∈ ball (0:ℂ) r) :
    circleAverage (poissonKernel 0 w) 0 r = 1 := by
  have hr : 0 < r := lt_of_le_of_lt dist_nonneg (mem_ball.mp hw)
  have hc : ContinuousOn (poissonKernel 0 w) (sphere 0 |r|) := by
    apply continuousOn_poissonKernel_sphere
    rw [abs_of_pos hr,mem_sphere]
    exact (mem_ball.mp hw).ne
  have h : DiffContOnCl ℂ (fun _ : ℂ => (1:ℂ)) (ball 0 r) :=
    ⟨differentiableOn_const _,continuousOn_const⟩
  have he := h.circleAverage_poissonKernel_smul hw
  apply Complex.ofReal_injective
  rw [Complex.ofReal_one]
  change Complex.ofRealCLM (circleAverage (poissonKernel 0 w) 0 r) = _
  rw [← Complex.ofRealCLM.circleAverage_comp_comm hc.circleIntegrable']
  have hfun : Complex.ofRealCLM ∘ poissonKernel 0 w =
      poissonKernel 0 w • (fun _ => (1:ℂ)) := by
    ext z : 1
    simp [Complex.real_smul]
  rw [hfun,he]

def bound (w : ℂ) : ℝ := 2 / ((1 - ‖w‖)/2)

theorem point_estimate (hf : DifferentiableOn ℂ f (ball 0 1))
    (hr : (1 + ‖w‖)/2 < r) (hr' : r < 1) (C : ℝ) :
    ‖f w‖ ≤ C + bound w * circleAverage (excess f C) 0 r := by
  have hw' : ‖w‖ < r := by linarith
  have hw : w ∈ ball (0:ℂ) r := by rwa [mem_ball,dist_zero_right]
  have hr₀ : 0 < r := lt_of_le_of_lt (norm_nonneg _) hw'
  let K := poissonKernel 0 w
  have hk : ContinuousOn K (sphere 0 |r|) := by
    apply continuousOn_poissonKernel_sphere
    rw [abs_of_pos hr₀,mem_sphere]
    exact (mem_ball.mp hw).ne
  have hc : ContinuousOn f (sphere 0 |r|) := by
    rw [abs_of_pos hr₀]
    exact hf.continuousOn.mono (sphere_subset_closedBall.trans (closedBall_subset_ball hr'))
  have he : ContinuousOn (excess f C) (sphere 0 |r|) :=
    fun z hz => ((hc z hz).norm.sub continuousWithinAt_const).max continuousWithinAt_const
  have h₁ : CircleIntegrable (C • K) 0 r := (continuousOn_const.smul hk).circleIntegrable'
  have h₂ : CircleIntegrable (bound w • excess f C) 0 r :=
    (continuousOn_const.smul he).circleIntegrable'
  have h₃ : CircleIntegrable (fun z => ‖(K • f) z‖) 0 r := (hk.smul hc).norm.circleIntegrable'
  have hd : DiffContOnCl ℂ f (ball 0 r) :=
    ⟨hf.mono (ball_subset_ball hr'.le),hf.continuousOn.mono
      (closure_ball_subset_closedBall.trans (closedBall_subset_ball hr'))⟩
  calc
    ‖f w‖ = ‖circleAverage (K • f) 0 r‖ := by rw [hd.circleAverage_poissonKernel_smul hw]
    _ ≤ circleAverage (fun z => ‖(K • f) z‖) 0 r := norm_circleAverage_le_circleAverage_norm
    _ ≤ circleAverage (C • K + bound w • excess f C) 0 r := by
      refine circleAverage_mono h₃ (h₁.add h₂) ?_
      intro z hz
      rw [abs_of_pos hr₀] at hz
      have hz' : ‖z‖ = r := by simpa only [mem_sphere,dist_zero_right] using hz
      have hK : 0 ≤ K z := by
        unfold K
        rw [poissonKernel_def,sub_zero,sub_zero,hz']
        exact div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hw'.le _))
          (sq_nonneg _)
      have hU : K z ≤ bound w := by
        unfold K
        rw [poissonKernel_eq_re_herglotzRieszKernel,Function.comp_apply,
          herglotzRieszKernel_def]
        apply (re_herglotzRieszKernel_le hz hw).trans
        rw [sub_zero,bound]
        exact div_le_div₀ (by norm_num) (by linarith) (by linarith) (by linarith)
      change ‖K z • f z‖ ≤ C * K z + bound w * excess f C z
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hK]
      have ht : ‖f z‖ - C ≤ excess f C z := le_max_left _ _
      have hu : 0 ≤ excess f C z := le_max_right _ _
      linarith [mul_le_mul_of_nonneg_left ht hK,mul_le_mul_of_nonneg_right hU hu]
    _ = _ := by
      rw [circleAverage_add h₁ h₂,circleAverage_smul,circleAverage_smul,
        smul_eq_mul,smul_eq_mul,show circleAverage K 0 r = 1 from ker_mean hw,mul_one]


def ringRadius (i : ℕ) := (radius i)⁻¹

theorem ring_lt (i : ℕ) : ringRadius i < 1 :=
  inv_lt_one_of_one_lt₀ (radius_lt i)

theorem ring_pos (i : ℕ) : 0 < ringRadius i :=
  inv_pos.mpr (zero_lt_one.trans (radius_lt i))

theorem ring_limit : Tendsto ringRadius atTop (𝓝 1) := by
  have hr : Tendsto radius atTop (𝓝 1) := by
    simpa only [add_zero] using! tendsto_one_div_add_atTop_nhds_zero_nat.const_add (1:ℝ)
  simpa only [inv_one] using! hr.inv₀ one_ne_zero

theorem mean_formula (g : ℂ → ℝ) (r : ℝ) :
    circleAverage g 0 r =
      (2*π)⁻¹ * ∫ θ in Ioc (-π) π, g (circleMap 0 r θ) := by
  rw [circleAverage_eq_integral_add (-π),smul_eq_mul,
    intervalIntegral.integral_comp_add_right (fun x => g (circleMap 0 r x)),
    zero_add,show 2*π + -π = π by ring,
    intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π)]

theorem maximum (hf : DifferentiableOn ℂ f (ball 0 1))
    {B : ℝ} (hB : 0 < B) (hb : ∀ z ∈ ball (0:ℂ) 1, z ≠ 0 → ‖f z‖ ≤ B)
    (hC : 0 < C)
    (ha : ∀ᵐ θ ∂volume.restrict (Ioc (-π) π),
      ∀ᶠ i in atTop, ‖f (circleMap 0 (ringRadius i) θ)‖ ≤ C)
    (hw : w ∈ ball (0:ℂ) 1) : ‖f w‖ ≤ C := by
  let μ := (volume : Measure ℝ).restrict (Ioc (-π) π)
  let F := fun (i : ℕ) (θ : ℝ) => excess f C (circleMap 0 (ringRadius i) θ)
  have hnorm (i : ℕ) (θ : ℝ) : ‖circleMap 0 (ringRadius i) θ‖ = ringRadius i := by
    rw [norm_circleMap_zero,abs_of_pos (ring_pos i)]
  have hm (i : ℕ) (θ : ℝ) : circleMap 0 (ringRadius i) θ ∈ ball (0:ℂ) 1 := by
    rw [mem_ball,dist_zero_right,hnorm]
    exact ring_lt i
  have hc : ∀ i, AEStronglyMeasurable (F i) μ := by
    intro i
    have he : Continuous (fun θ => f (circleMap 0 (ringRadius i) θ)) :=
      hf.continuousOn.comp_continuous (continuous_circleMap _ _) (hm i)
    exact ((he.norm.sub continuous_const).max continuous_const).aestronglyMeasurable
  have hd : ∀ i, ∀ᵐ θ ∂μ, ‖F i θ‖ ≤ B := by
    intro i
    apply Eventually.of_forall
    intro θ
    have hn := norm_pos_iff.mp ((ring_pos i).trans_eq (hnorm i θ).symm)
    have he := hb _ (hm i θ) hn
    unfold F excess
    rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith) hB.le
  have hl : ∀ᵐ θ ∂μ, Tendsto (fun i => F i θ) atTop (𝓝 0) := by
    filter_upwards [ha] with θ hθ
    apply tendsto_const_nhds.congr'
    filter_upwards [hθ] with i hi
    exact (max_eq_right (sub_nonpos.mpr hi)).symm
  have hi := tendsto_integral_of_dominated_convergence (fun _ => B) hc
    (show Integrable (fun _ => B) μ from integrableOn_const measure_Ioc_lt_top.ne) hd hl
  have ht : Tendsto (fun i => C + bound w * ((2*π)⁻¹ * ∫ θ, F i θ ∂μ)) atTop (𝓝 C) := by
    simpa only [integral_zero,mul_zero,add_zero] using!
      ((hi.const_mul ((2*π)⁻¹)).const_mul (bound w)).const_add C
  apply ge_of_tendsto ht
  rw [mem_ball,dist_zero_right] at hw
  have hr : (1 + ‖w‖)/2 < 1 := by linarith
  filter_upwards [ring_limit.eventually (lt_mem_nhds hr)] with i hi'
  have hm' := point_estimate hf hi' (ring_lt i) C
  rw [mean_formula] at hm'
  exact hm'

end Gap
end ANNS.ChapterIII.Dynamics.Perez
