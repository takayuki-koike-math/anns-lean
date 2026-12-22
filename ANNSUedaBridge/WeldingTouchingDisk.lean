module

public import ANNSUedaBridge.WeldingRealRemainder

/-! # ANNS III.3.11. A family of discs tangent to the real line from above. -/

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

namespace Welding
variable {f g h k u v : ℂ → ℂ} {x y z d e μ : ℂ} {r : ℝ} {U V : Set ℂ}

open ANNS.ChapterIII.SmallCycles

open scoped ContDiff
variable {l m n : ℂ → ℂ}

open scoped ComplexConjugate
variable {a b : ℂ}

variable {R δ ε B t : ℝ} {pole : ℝ → ℂ}

variable {P F G : ℂ → ℂ}

variable {s u₀ v₀ : ℝ}
open ANNS.ChapterIII
variable {L : ℂ → ℂ} {N : WithTop ℕ∞}

open Complex (I)
variable {φ ψ : ℝ → ℂ} {n m₁ : ℕ}

def tangentModel (r : ℝ) (z : ℂ) := (r:ℂ) * I * (1-z)

@[simp] theorem tangent_one (r : ℝ) : tangentModel r 1 = 0 := by simp [tangentModel]

theorem tangent_norm (hr : 0 < r) (hz : ‖z‖ < 1) :
    ‖tangentModel r z‖ < 2 * r := by
  rw [tangentModel,norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hr,mul_comm (2:ℝ)]
  apply mul_lt_mul_of_pos_left _ hr
  apply (norm_sub_le (1:ℂ) z).trans_lt
  rw [norm_one];linarith

theorem tangent_height (hr : 0 < r) (hz : ‖z‖ < 1) :
    ‖tangentModel r z‖^2 < 2 * r * (tangentModel r z).im := by
  have i : ‖1-z‖^2 = 1 + ‖z‖^2 - 2 * z.re := by
    simp [← Complex.normSq_eq_norm_sq,Complex.normSq_sub]
  have w : (tangentModel r z).im = r * (1-z.re) := by
    simp [tangentModel,Complex.mul_im,Complex.mul_re]
  rw [w,tangentModel,norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hr,mul_pow,i]
  have b : 0 < r^2 * (1-‖z‖^2) := mul_pos (by positivity) (by nlinarith [norm_nonneg z])
  linarith

end Welding
end
end ANNS.ChapterIII.Dynamics
