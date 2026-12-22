module

public import ANNSUedaBridge.NewtonSeries
public import ANNSUedaBridge.StabilityCauchy

/-! # ANNS III.3.13(i). Solving the additive equation on a smaller disk. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Newton
open Schroeder SmallCycles
variable {μ z w : ℂ} {f u T : ℂ → ℂ} {r s d ε M C : ℝ} {n N : ℕ}

open SiegelMajorant
variable {p : Series}

def steps (μ : ℂ) (p : Series) (n : ℕ) :=
  if 2 ≤ n then p.coeff n / (μ-μ^n) else 0

theorem Arithmetic.correct (a : Arithmetic μ N)
    (e : p.coeff 0 = 0) (e' : p.coeff 1 = 0) (n : ℕ) :
    (μ-μ^n) * steps μ p n = p.coeff n := by
  by_cases h : 2 ≤ n
  · rw [steps,ite_eq_left h,mul_div_cancel₀ _ (a.simple _ h)]
  interval_cases n <;> simp [steps,e,e']

theorem Arithmetic.summable (a : Arithmetic μ N)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 r)) (p₀ : HasFPowerSeriesAt f p 0)
    (b : ∀ z ∈ closedBall (0:ℂ) r, ‖f z‖ ≤ ε)
    (hd : 0 < d) (hd' : d < r) (hr : r ≤ 1) :
    Summable (fun j => ‖steps μ p j‖ * (r-d)^j) ∧
    ∑' j, ‖steps μ p j‖ * (r-d)^j ≤ loss N d * ε := by
  have pr := hd.trans hd'
  have he := (norm_nonneg _).trans (b 0 (mem_closedBall_self pr.le))
  apply sum_bound (fun _ => norm_nonneg _) _ he hd hd' hr
  intro j
  by_cases h : 2 ≤ j
  · have c := Stability.coeff_bound p₀ hf pr (fun _ hz => b _ (sphere_subset_closedBall hz)) j rfl
    rw [steps,ite_eq_left h,norm_div,div_eq_mul_inv,mul_right_comm]
    exact mul_le_mul c (a.size _ h) (by positivity) he
  rw [steps,ite_eq_right h,norm_zero,zero_mul]
  positivity

theorem Arithmetic.identity {R : ENNReal} (a : Arithmetic μ N)
    (h : HasFPowerSeriesOnBall f p 0 R) (e : f 0 = 0) (e' : deriv f 0 = 0)
    (v : HasFPowerSeriesOnBall u (expansion (steps μ p)) 0 (ENNReal.ofReal s))
    (hz : z ∈ ball 0 s) (hz' : z ∈ eball (0:ℂ) R) :
    μ*u z - u (μ*z) = f z := by
  have hz₁ : μ*z ∈ ball (0:ℂ) s := by
    rw [mem_ball_zero_iff,norm_mul,a.unit,one_mul]; exact mem_ball_zero_iff.mp hz
  have h₁ := Stability.series_sum v (by rwa [eball_ofReal] : z ∈ eball (0:ℂ) (ENNReal.ofReal s))
  have h₂ := Stability.series_sum v (by rwa [eball_ofReal] : μ*z ∈ eball (0:ℂ) (ENNReal.ofReal s))
  rw [expansion_coeff] at h₁ h₂
  have w := exponent h.hasFPowerSeriesAt
  refine ((h₁.mul_left μ).sub h₂).unique ((Stability.series_sum h hz').congr ?_)
  intro t
  apply Finset.sum_congr rfl
  intro n _
  dsimp only
  rw [mul_pow,← a.correct (w.1.trans e) (w.2.trans e') n]
  ring

end Newton
end
end ANNS.ChapterIII.Dynamics
