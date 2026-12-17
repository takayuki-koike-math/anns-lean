module

public import Oka.CutTaylor
public import Oka.Bounded
public import Oka.Family

/-! # ANNS III.1.18, (109). Applying Oka.CutTaylor separately on each coordinate disc -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000

namespace ANNS.ChapterIII.Hartogs

open Filter Set Metric
open scoped Topology NNReal Classical
variable {f : ℂ → ℂ} {R r M : ℝ} {z : ℂ}

open Oka.Grauert

/-- Use the coefficients of Oka.CutTaylor. The base point is immaterial for a single slice. -/
def coeff (f : ℂ → ℂ) (k : ℕ) := Cut.taylor (fun p : ℂ × ℂ ↦ f p.2) k 0

theorem coeff_eq (f : ℂ → ℂ) (k : ℕ) :
    coeff f k = (k.factorial : ℂ)⁻¹ * iteratedDeriv k f 0 := rfl

theorem deriv_scale (c : ℂ) (k : ℕ) (hf : AnalyticAt ℂ f (c*z)) :
    iteratedDeriv k (fun x ↦ f (c*x)) z = c^k * iteratedDeriv k f (c*z) := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    have hg : iteratedDeriv k (fun x ↦ f (c*x)) =ᶠ[𝓝 z]
        (fun y ↦ c^k * iteratedDeriv k f (c*y)) := by
      filter_upwards [(continuousAt_const.mul continuousAt_id).eventually
        ((isOpen_analyticAt ℂ f).eventually_mem hf)] with y hy using ih hy
    have ha (i : ℕ) : AnalyticAt ℂ (iteratedDeriv i f) (c*z) := by
      induction i with
      | zero => simpa only [iteratedDeriv_zero] using hf
      | succ i h => rw [iteratedDeriv_succ];exact h.deriv
    have hd := (((ha k).differentiableAt.hasDerivAt).comp z
      ((hasDerivAt_id' z).const_mul c)).const_mul (c^k)
    rw [iteratedDeriv_succ,hg.deriv_eq,iteratedDeriv_succ]
    have hd' := hd.deriv
    simp only [Function.comp_def,mul_one] at hd'
    rw [hd',pow_succ]
    ring

theorem scale_tube (hR : 0 < R) (hf : DifferentiableOn ℂ f (ball 0 R)) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ f (R * p.2)) (Cut.tube ℂ) := by
  intro p hp
  have hw : (R : ℂ) * p.2 ∈ ball 0 R := by
    rw [mem_ball,dist_zero_right,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
    exact mul_lt_of_lt_one_right hR hp
  exact (hf.analyticAt (isOpen_ball.mem_nhds hw)).comp
    (f := fun p : ℂ × ℂ ↦ (R:ℂ) * p.2) (analyticAt_const.mul analyticAt_snd)

theorem coeff_scale (hR : 0 < R) (hf : DifferentiableOn ℂ f (ball 0 R)) (k : ℕ) :
    Cut.taylor (fun p : ℂ × ℂ ↦ f (R * p.2)) k 0 = (R:ℂ)^k * coeff f k := by
  have ha := hf.analyticAt (ball_mem_nhds (0 : ℂ) hR)
  have he := deriv_scale (z := 0) (f := f) (R:ℂ) k (by rwa [mul_zero])
  rw [mul_zero] at he
  rw [coeff_eq,Cut.taylor,Cut.vertical,he]
  ring

theorem coeff_hasSum (hf : DifferentiableOn ℂ f (ball 0 R)) (hz : ‖z‖ < R) :
    HasSum (fun k ↦ coeff f k * z^k) (f z) := by
  have hR := (norm_nonneg _).trans_lt hz
  have hn : (R:ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have h : ‖z / R‖ < 1 := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
    exact (div_lt_one hR).mpr hz
  have hs := Cut.taylor_sum (scale_tube hR hf) 0 h
  rw [mul_div_cancel₀ _ hn] at hs
  refine hs.congr_fun fun n ↦ ?_
  rw [coeff_scale hR hf,div_pow]
  field_simp

theorem formula_109 (hR : 0 < R) (hf : DifferentiableOn ℂ f (ball 0 R))
    (h : ∀ z ∈ ball (0 : ℂ) R, ‖f z‖ ≤ M) (k : ℕ) : ‖coeff f k‖ ≤ M / R^k := by
  have hh (t : ℝ) (ht : t ∈ Ioo 0 1) :
      t^k * ‖Cut.taylor (fun p : ℂ × ℂ ↦ f (R * p.2)) k 0‖ ≤ M := by
    refine Cut.taylor_bound (scale_tube hR hf) 0 ht.1 ht.2 ?_ k
    intro w hw
    apply h
    rw [mem_ball,dist_zero_right,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
    exact mul_lt_of_lt_one_right hR (by simpa [mem_sphere] using (mem_sphere.mp hw).trans_lt ht.2)
  have ht : Tendsto (fun t : ℝ ↦ t) (𝓝[<] (1:ℝ)) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hi := le_of_tendsto
    (ht.pow k
      |>.mul_const ‖Cut.taylor (fun p : ℂ × ℂ ↦ f (R * p.2)) k 0‖)
    (Eventually.mono (Ioo_mem_nhdsLT zero_lt_one) hh)
  rw [one_pow,one_mul,coeff_scale hR hf,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hR,mul_comm] at hi
  exact (le_div_iff₀ (pow_pos hR _)).mpr hi

end ANNS.ChapterIII.Hartogs
