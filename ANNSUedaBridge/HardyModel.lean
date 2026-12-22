module

public import ANNSUedaBridge.HardySpace

/-! # ANNS III.3.13. Recovering analytic representatives and their Taylor coefficients. -/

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

theorem ext (s : ℕ) (h : ∀ n, coef s a n = coef s b n) : a = b := by
  refine lp.ext (funext fun n => ?_)
  rw [← weighted s a n,← weighted s b n,h]

@[simp] theorem coef_zero (s n : ℕ) : coef s 0 n = 0 := by simp [coef]

@[simp] theorem coef_add (s : ℕ) (a b : H) (n : ℕ) :
    coef s (a+b) n = coef s a n + coef s b n := by simp [coef,add_div]

@[simp] theorem coef_smul (s : ℕ) (x : ℂ) (a : H) (n : ℕ) :
    coef s (x • a) n = x * coef s a n := by simp [coef,mul_div_assoc]

theorem summable {r : ℝ} (s : ℕ) (a : H) (hr : 0 ≤ r) (lt : r < 1) :
    Summable (fun n : ℕ => ‖coef s a n‖ * r^n) :=
  Summable.of_nonneg_of_le (fun _ => by positivity)
    (fun n => mul_le_mul_of_nonneg_right (coef_le s a n) (by positivity))
    ((summable_geometric_of_lt_one hr lt).mul_left ‖a‖)

def realize (s : ℕ) (a : H) : ℂ → ℂ := (expansion (coef s a)).sum

theorem series (s : ℕ) (a : H) :
    HasFPowerSeriesAt (realize s a) (expansion (coef s a)) 0 := by
  have v : Schroeder.Converges (coef s a) :=
    ⟨1/2,by norm_num,summable s a (by norm_num) (by norm_num)⟩
  exact ((expansion _).hasFPowerSeriesOnBall v.radius).hasFPowerSeriesAt

theorem faithful (e : realize s a =ᶠ[𝓝 0] realize s b) : a = b := by
  have h := congrArg (fun p : Schroeder.Series => p.coeff)
    ((same_germ (series s a) (series s b)).mp e)
  simp only [expansion_coeff] at h
  exact ext s (congrFun h)

theorem value (s : ℕ) (a : H) : realize s a 0 = coef s a 0 :=
  ((exponent (series s a)).1.symm.trans (congrFun (expansion_coeff _) 0))

end Schwarzian.Space
end
end ANNS.ChapterIII.Dynamics
