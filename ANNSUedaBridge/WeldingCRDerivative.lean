module

public import ANNSUedaBridge.WeldingJetError

/-! # ANNS III.3.11. Conformal first jet of the extension along the real axis. -/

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

theorem CR₂_deriv (a : DifferentiableAt ℝ F z) (b : CR₂ F z = 0) :
    HasDerivAt F (fderiv ℝ F z 1) z := by
  apply hasFDerivAt_of_restrictScalars ℝ a.hasFDerivAt
  apply ContinuousLinearMap.ext
  intro v
  change v * (fderiv ℝ F z) 1 = (fderiv ℝ F z) v
  have m : fderiv ℝ F z I = I * fderiv ℝ F z 1 := by
    rw [CR₂] at b
    linear_combination -I * b + fderiv ℝ F z I * Complex.I_sq
  have w : v.re • (1:ℂ) + v.im • I = v := by
    simp [Complex.real_smul]
  conv => rhs; rw [← w,map_add,map_smul,map_smul,m]
  simp only [Complex.real_smul]
  rw [← mul_assoc, ← add_mul,Complex.re_add_im]

theorem arcJet_deriv (a : ContDiff ℝ ∞ φ) (n : ℕ) (t : ℝ) :
    HasDerivAt (arcJet φ (n+1)) (deriv φ t) t := by
  have b := CR₂_deriv ((arcJet_smooth a (n+1)).differentiable (by simp) t)
    (by rw [CR₂_jet a];simp [vertical])
  have v := b.scomp t (Complex.ofRealCLM.hasDerivAt)
  have e : arcJet φ (n+1) ∘ Complex.ofReal = φ := by ext1; simp
  rw [e] at v
  rw [v.deriv]
  simpa using b

end Welding
end
end ANNS.ChapterIII.Dynamics
