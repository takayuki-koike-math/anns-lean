module

public import ANNSUedaBridge.SchroederDivisors
public import ANNSUedaBridge.SmallCyclesAngles
public import ANNS.ChapterI.Diophantine

/-! # ANNS III.3.10(ii). The gaps on the unit circle and the exponential parametrization -/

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

namespace Schroeder
open SiegelMajorant
variable {f h : ℂ → ℂ} {a b c : ℕ → ℂ} {μ z : ℂ} {k n : ℕ}


variable {p q : Series}


variable {e : ℕ → ℝ} {α R M : ℝ}

open SmallCycles
variable {θ : ℝ}

/-- The divisor with exponent j is exactly the coefficient at degree j+1. -/
def gap (μ : ℂ) (j : ℕ) : ℝ := ‖μ^j - 1‖

theorem gap_sub (hμ : ‖μ‖ = 1) {i j : ℕ} (h : j ≤ i) :
    gap μ (i-j) ≤ gap μ i + gap μ j := by
  have e : gap μ (i-j) = ‖μ^i - μ^j‖ := by
    have t : (μ^(i-j)-1) * μ^j = μ^i - μ^j := by
      rw [sub_mul,one_mul,← pow_add,Nat.sub_add_cancel h]
    rw [← t,norm_mul,norm_pow,hμ,one_pow,mul_one]
    rfl
  rw [e]
  simpa only [gap,dist_eq_norm,norm_sub_rev (1:ℂ)] using dist_triangle (μ^i) 1 (μ^j)

theorem gap_eq (hμ : ‖μ‖ = 1) (hn : 2 ≤ n) : gap μ (n-1) = ‖μ^n - μ‖ := by
  have t : (μ^(n-1)-1) * μ = μ^n - μ := by
    rw [sub_mul,one_mul,← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ n)]
  rw [← t,norm_mul,hμ,mul_one]
  rfl

theorem centered_angle (θ : ℝ) (n : ℕ) (m : ℤ) :
    rot θ ^ n = Complex.exp (((2*Real.pi*((n:ℝ)*θ-m)):ℝ) * Complex.I) := by
  rw [rot_real,← Complex.exp_natCast_mul]
  push_cast
  have e : 2 * (Real.pi:ℂ) * (n * (θ:ℂ) - m) * Complex.I =
      n * (2 * (Real.pi:ℂ) * θ * Complex.I) - m * (2 * (Real.pi:ℂ) * Complex.I) := by ring
  rw [e,Complex.exp_sub,Complex.exp_int_mul_two_pi_mul_I,div_one]

theorem gap_angle (θ : ℝ) (n : ℕ) (m : ℤ) :
    gap (rot θ) n = 2 * |Real.sin (Real.pi * (n*θ-m))| := by
  let y := Real.pi * (n*θ-m)
  have e : Complex.exp (((2*Real.pi*((n:ℝ)*θ-m)):ℝ) * Complex.I) - 1 =
      Complex.exp ((y:ℂ)*Complex.I) *
      (Complex.exp ((y:ℂ)*Complex.I) - Complex.exp (-(y:ℂ)*Complex.I)) := by
    rw [mul_sub (Complex.exp _),← Complex.exp_add,← Complex.exp_add,neg_mul,add_neg_cancel,Complex.exp_zero]
    congr 2
    unfold y
    push_cast
    ring
  have t : Complex.exp ((y:ℂ)*Complex.I) - Complex.exp (-(y:ℂ)*Complex.I) =
      2 * (Real.sin y:ℂ) * Complex.I := by
    rw [Complex.exp_mul_I,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg,Complex.ofReal_sin]
    ring
  rw [gap,centered_angle θ n m,e,t,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,
    norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  simp [y]

end Schroeder

end
end ANNS.ChapterIII.Dynamics
