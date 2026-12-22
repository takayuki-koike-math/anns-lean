module

public import ANNSUedaBridge.HardyUnit

/-! # ANNS III.3.13. The inverse of the rotation difference as a bounded linear operator. -/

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

theorem div_estimate (w : Gap μ c) (s : ℕ) (a : H) (n : ℕ) :
    weight s n * ‖divide μ (coef (s+2) a) n‖ ≤ (4/c)*‖a n‖ := by
  have h := w.pos
  refine (mul_le_mul_of_nonneg_left (w.divisor _ n) (weight_pos s n).le).trans ?_
  rw [← norm_scale (s+2) a n]
  unfold weight
  rw [pow_add]
  have e : ((n:ℝ)+2)^2 ≤ 4*((n:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  calc
    _ ≤ ((n:ℝ)+1)^s * (‖coef (s+2) a n‖ * (4*((n:ℝ)+1)^2) / c) := by gcongr
    _ = _ := by ring

def solveD (w : Gap μ c) (s : ℕ) : H →L[ℂ] H :=
  LinearMap.mkContinuous ({
    toFun := fun a => encode (w.hardy s (hardy _ a))
    map_add' := fun a b => ext s fun n => by simp [divide,add_div]
    map_smul' := fun k a => ext s fun n => by simp [divide,mul_div_assoc]
  } : H →ₗ[ℂ] H) (4/c) fun a => by
    change ‖encode (w.hardy s (hardy _ a))‖ ≤ _
    have hc := w.pos
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow]
    refine hasSum_le (fun n => ?_) (l2 _) ((l2 a).mul_left _)
    rw [← norm_scale s _ n,coef_encode,← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (weight_pos _ _).le (norm_nonneg _)) (div_estimate w s a n) _

theorem D_solveD (w : Gap μ c) (s : ℕ) (a : H) :
    D μ (realize s (solveD w s a)) =ᶠ[𝓝 0] realize (s+2) a := by
  apply (D_iff w.no_root (series s _) (series (s+2) a)).mpr
  rw [expansion_coeff,expansion_coeff]
  exact funext fun _ => coef_encode (w.hardy s (hardy _ a))

end Schwarzian.Space
end
end ANNS.ChapterIII.Dynamics
