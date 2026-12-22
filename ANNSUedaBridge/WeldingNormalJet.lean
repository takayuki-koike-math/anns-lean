module

public import ANNSUedaBridge.WeldingBoundaryModulus

/-! # ANNS III.3.11. Finite almost-analytic extension of a smooth parametrized arc. -/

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

def CR₂ (F : ℂ → ℂ) (z : ℂ) : ℂ := fderiv ℝ F z 1 + I * fderiv ℝ F z I

def vertical (z : ℂ) : ℂ := (z.im:ℂ) * I

def arcCoeff (φ : ℝ → ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  iteratedDeriv n φ z.re / n.factorial

def arcTerm (φ : ℝ → ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  vertical z ^ n * arcCoeff φ n z

def arcJet (φ : ℝ → ℂ) : ℕ → ℂ → ℂ
  | 0 => arcTerm φ 0
  | n + 1 => arcJet φ n + arcTerm φ (n+1)

theorem iter_smooth (a : ContDiff ℝ ∞ φ) (n : ℕ) : ContDiff ℝ ∞ (iteratedDeriv n φ) := by
  induction n with
  | zero => simpa using a
  | succ n ih => rw [iteratedDeriv_succ];exact (contDiff_infty_iff_deriv.mp ih).2

theorem vertical_smooth : ContDiff ℝ ∞ vertical :=
  (Complex.ofRealCLM.contDiff.comp Complex.imCLM.contDiff).mul contDiff_const

theorem arcCoeff_smooth (a : ContDiff ℝ ∞ φ) (n : ℕ) : ContDiff ℝ ∞ (arcCoeff φ n) :=
  ((iter_smooth a n).comp Complex.reCLM.contDiff).div_const _

theorem arcTerm_smooth (a : ContDiff ℝ ∞ φ) (n : ℕ) : ContDiff ℝ ∞ (arcTerm φ n) :=
  (vertical_smooth.pow n).mul (arcCoeff_smooth a n)

theorem arcJet_smooth (a : ContDiff ℝ ∞ φ) (n : ℕ) : ContDiff ℝ ∞ (arcJet φ n) := by
  induction n with
  | zero => exact arcTerm_smooth a 0
  | succ n ih => rw [arcJet];exact ih.add (arcTerm_smooth a (n+1))

@[simp] theorem arcJet_real (φ : ℝ → ℂ) (n : ℕ) (t : ℝ) : arcJet φ n t = φ t := by
  induction n with
  | zero => simp [arcJet,arcTerm,arcCoeff]
  | succ n ih => simp [arcJet,arcTerm,vertical,ih]

end Welding
end
end ANNS.ChapterIII.Dynamics
