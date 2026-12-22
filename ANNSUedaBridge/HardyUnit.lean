module

public import ANNSUedaBridge.HardyAlgebra

/-! # ANNS III.3.13. Constant series and inclusion of weighted spaces. -/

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

namespace Schwarzian.Space
open Schroeder

variable {s t n m : ℕ} {a b u v : H} {x z μ : ℂ} {c : ℝ} {f g : ℕ → ℂ}

def unit : H := lp.single (E:=fun _ : ℕ => ℂ) 2 0 1

@[simp] theorem ev_unit (s : ℕ) (hz : ‖z‖ < 1) : ev s hz unit = 1 := by
  rw [ev_apply,eval_sum,tsum_eq_single 0]
  · simp [coef,unit,weight]
  intro n h
  simp [coef,unit,Pi.single_eq_of_ne h]

theorem unit_mul (hs : 0 < s) (a : H) : mul hs unit a = a :=
  ev_ext s fun z hz => by simp

theorem mul_unit (hs : 0 < s) (a : H) : mul hs a unit = a :=
  ev_ext s fun z hz => by simp

theorem mono_est (h : t ≤ s) (a : H) (n : ℕ) :
    (weight t n * ‖coef s a n‖)^2 ≤ ‖a n‖^2 := by
  have e : weight t n ≤ weight s n := pow_le_pow_right₀ (by simp) h
  exact pow_le_pow_left₀ (mul_nonneg (weight_pos _ _).le (norm_nonneg _))
    ((mul_le_mul_of_nonneg_right e (norm_nonneg _)).trans_eq (norm_scale _ _ _)) _

theorem mono (h : t ≤ s) (a : H) : Hardy t (coef s a) :=
  Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (mono_est h a) (l2 a).summable

def lower (h : t ≤ s) : H →L[ℂ] H :=
  LinearMap.mkContinuous ({
    toFun := fun a => encode (mono h a)
    map_add' := fun a b => ext t fun n => by simp
    map_smul' := fun c a => ext t fun n => by simp
  } : H →ₗ[ℂ] H) 1 fun a => by
    change ‖encode (mono h a)‖ ≤ _
    rw [one_mul]
    refine le_of_sq_le_sq (hasSum_le (fun n => ?_) (l2 _) (l2 _)) (norm_nonneg _)
    rw [← norm_scale t _ n,coef_encode]
    exact mono_est h a n

@[simp] theorem coef_lower (h : t ≤ s) (a : H) (n : ℕ) :
    coef t (lower h a) n = coef s a n := coef_encode (mono h a)

@[simp] theorem ev_lower (h : t ≤ s) (a : H) (hz : ‖z‖ < 1) :
    ev t hz (lower h a) = ev s hz a := by simp only [ev_apply,eval_sum,coef_lower]

end Schwarzian.Space
end
end ANNS.ChapterIII.Dynamics
