module

public import ANNSUedaBridge.HardyCoordinates

/-! # ANNS III.3.13. Bounded differentiation from order s+1 to order s. -/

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

variable {s t n m : ℕ} {a b u v : H} {x z μ : ℂ} {c : ℝ} {f g : ℂ → ℂ} {p : Schroeder.Series}

def diff (f : ℕ → ℂ) (n : ℕ) : ℂ := ((n:ℂ)+1) * f (n+1)

theorem diff_bound (s : ℕ) (a : H) (n : ℕ) :
    (weight s n * ‖diff (coef (s+1) a) n‖)^2 ≤ ‖a (n+1)‖^2 := by
  have h : ‖(n:ℂ)+1‖ = (n:ℝ)+1 := by
    simpa only [Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one] using
      (Complex.norm_of_nonneg (show 0 ≤ (n:ℝ)+1 by positivity))
  rw [diff,norm_mul,h,← norm_scale (s+1) a (n+1),← mul_assoc,weight,weight,← pow_succ]
  push_cast
  gcongr
  linarith

theorem diff_hardy (s : ℕ) (a : H) : Hardy s (diff (coef (s+1) a)) :=
  Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (diff_bound s a)
    ((summable_nat_add_iff 1).mpr (l2 a).summable)

def differentiate (s : ℕ) : H →L[ℂ] H :=
  LinearMap.mkContinuous ({
    toFun := fun a => encode (diff_hardy s a)
    map_add' := fun a b => ext s fun n => by simp [diff,mul_add]
    map_smul' := fun k a => ext s fun n => by simp [diff]; ring
  } : H →ₗ[ℂ] H) 1 fun a => by
    change ‖encode (diff_hardy s a)‖ ≤ _
    rw [one_mul]
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    refine le_trans (hasSum_le (fun n => ?_) (l2 _) ((hasSum_nat_add_iff' 1).mpr (l2 a)))
      (sub_le_self _ (by positivity))
    rw [← norm_scale s _ n,coef_encode]
    exact diff_bound s a n

theorem deriv_realize (s : ℕ) (a : H) :
    deriv (realize (s+1) a) =ᶠ[𝓝 0] realize s (differentiate s a) :=
  (deriv_iff _ _ _).mpr fun _ => (coef_encode (diff_hardy s a)).symm

end Schwarzian.Space
end
end ANNS.ChapterIII.Dynamics
