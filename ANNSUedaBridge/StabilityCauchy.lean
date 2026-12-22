module

public import ANNSUedaBridge.StabilityInverse

/-! # ANNS III.3.11. Cauchy bounds on the normalized coefficients, including a subtracted linear part. -/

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
namespace Stability
open Schroeder SmallCycles
variable {α β C c M : ℝ} {q n m j N : ℕ}

open Welding
variable {r s R : ℝ} {h k : ℂ → ℂ} {x y z : ℂ}

variable {p : Series} {u : ℂ}

theorem norm_iterated (a : HasFPowerSeriesAt h p 0) (j : ℕ) :
    ‖iteratedDeriv j h 0‖ = j.factorial * ‖p.coeff j‖ := by
  obtain ⟨_,q⟩ := a
  rw [iteratedDeriv_eq_iteratedFDeriv,← q.factorial_smul,nsmul_eq_mul,norm_mul,
    Complex.norm_natCast]
  rfl

theorem coeff_bound (a : HasFPowerSeriesAt h p 0) (v : AnalyticOnNhd ℂ k (closedBall 0 r))
    (hr : 0 < r) (b : ∀ z ∈ sphere (0:ℂ) r, ‖k z‖ ≤ M)
    (j : ℕ) (e : iteratedDeriv j k 0 = iteratedDeriv j h 0) :
    ‖p.coeff j‖ * r^j ≤ M := by
  have d : DiffContOnCl ℂ k (ball 0 r) :=
    ⟨v.differentiableOn.mono ball_subset_closedBall,
      by rw [closure_ball _ hr.ne'];exact v.continuousOn⟩
  have t := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hr d b
  rw [e,norm_iterated a,le_div_iff₀ (by positivity),mul_assoc] at t
  exact le_of_mul_le_mul_left t (by positivity : (0:ℝ) < j.factorial)

theorem coeff_perturbation (a : HasFPowerSeriesAt h p 0) (v : AnalyticOnNhd ℂ h (closedBall 0 1))
    (b : ∀ z ∈ sphere (0:ℂ) 1, ‖h z - u*z‖ ≤ M) (j : ℕ) (hj : 2 ≤ j) :
    ‖p.coeff j‖ ≤ M := by
  have f : AnalyticOnNhd ℂ (fun z => h z - u*z) (closedBall 0 1) :=
    fun _ hz => (v _ hz).sub (analyticAt_const.mul analyticAt_id)
  have e : iteratedDeriv j (fun z => h z - u*z) 0 = iteratedDeriv j h 0 := by
    rw [iteratedDeriv_fun_sub a.analyticAt.contDiffAt (by fun_prop)]
    have l : iteratedDeriv j (fun z : ℂ => u*z) 0 = 0 := by
      change iteratedDeriv j (fun z : ℂ => u * id z) 0 = 0
      rw [iteratedDeriv_const_mul (n:=j) (x:=(0:ℂ)) (f:=id) u contDiffAt_id,iteratedDeriv_id,
        ite_eq_right (by omega : j ≠ 0),ite_eq_right (by omega : j ≠ 1),mul_zero]
    rw [l,sub_zero]
  simpa using coeff_bound a f zero_lt_one b j e

end Stability
end
end ANNS.ChapterIII.Dynamics
