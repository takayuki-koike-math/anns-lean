module

public import ANNSUedaBridge.WeldingCRRules

/-! # ANNS III.3.11. Exact factorization of the Cauchy–Riemann defect. -/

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

theorem arcError_eq (φ : ℝ → ℂ) (n : ℕ) (z : ℂ) :
    arcError φ n z = ((n:ℂ) + 1) * arcCoeff φ (n+1) z := by
  rw [arcError,arcCoeff,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  have h : (n:ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [← mul_div_assoc, mul_div_mul_left _ _ h]

theorem CR₂_term (a : ContDiff ℝ ∞ φ) (n : ℕ) (z : ℂ) :
    CR₂ (arcTerm φ (n+1)) z = vertical z ^ (n+1) * arcError φ (n+1) z -
      vertical z ^ n * arcError φ n z := by
  have v : DifferentiableAt ℝ vertical z := vertical_smooth.differentiable (by simp) _
  change CR₂ ((vertical ^ (n+1)) * arcCoeff φ (n+1)) z = _
  rw [CR₂_mul (v.pow _) ((arcCoeff_smooth a _).differentiable (by simp) _),
    CR₂_coeff a, CR₂_pow v,CR₂_vertical,arcError_eq φ n]
  simp only [Pi.pow_apply,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
  ring

theorem CR₂_jet (a : ContDiff ℝ ∞ φ) (n : ℕ) (z : ℂ) :
    CR₂ (arcJet φ n) z = vertical z ^ n * arcError φ n z := by
  induction n with
  | zero =>
    have q : arcJet φ 0 = arcCoeff φ 0 := by ext1; simp [arcJet,arcTerm]
    rw [q,CR₂_coeff a,pow_zero,one_mul]
  | succ n ih =>
    rw [arcJet,CR₂_add ((arcJet_smooth a n).differentiable (by simp) _)
      ((arcTerm_smooth a _).differentiable (by simp) _), ih, CR₂_term a]
    ring

@[simp] theorem norm_vertical (z : ℂ) : ‖vertical z‖ = |z.im| := by simp [vertical]

end Welding
end
end ANNS.ChapterIII.Dynamics
