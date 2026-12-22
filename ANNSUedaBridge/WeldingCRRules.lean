module

public import ANNSUedaBridge.WeldingNormalJet

/-! # ANNS III.3.11. The unnormalized Cauchy–Riemann operator on finite jets. -/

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

theorem CR₂_add (a : DifferentiableAt ℝ F z) (b : DifferentiableAt ℝ G z) :
    CR₂ (F + G) z = CR₂ F z + CR₂ G z := by
  simp only [CR₂,fderiv_add a b,add_apply];ring

theorem CR₂_mul (a : DifferentiableAt ℝ F z) (b : DifferentiableAt ℝ G z) :
    CR₂ (F * G) z = F z * CR₂ G z + G z * CR₂ F z := by
  simp only [CR₂,fderiv_mul a b,add_apply,smul_apply,
    smul_eq_mul];ring

theorem CR₂_pow (a : DifferentiableAt ℝ F z) (n : ℕ) :
    CR₂ (F ^ n) z = n * F z ^ (n - 1) * CR₂ F z := by
  simp only [CR₂,fderiv_pow n a,smul_apply,nsmul_eq_mul,smul_eq_mul];ring

theorem CR₂_vertical (z : ℂ) : CR₂ vertical z = -1 := by
  have h := (Complex.ofRealCLM.hasFDerivAt.comp z Complex.imCLM.hasFDerivAt).mul_const I
  unfold CR₂ vertical
  change fderiv ℝ (fun y => (Complex.ofRealCLM ∘ Complex.imCLM) y * I) z 1 +
    I * fderiv ℝ (fun y => (Complex.ofRealCLM ∘ Complex.imCLM) y * I) z I = -1
  rw [h.fderiv]
  simp

def arcError (φ : ℝ → ℂ) (n : ℕ) (z : ℂ) :=
  iteratedDeriv (n+1) φ z.re / n.factorial

theorem arcError_smooth (a : ContDiff ℝ ∞ φ) (n : ℕ) : ContDiff ℝ ∞ (arcError φ n) :=
  ((iter_smooth a (n+1)).comp Complex.reCLM.contDiff).div_const _

theorem CR₂_coeff (a : ContDiff ℝ ∞ φ) (n : ℕ) (z : ℂ) :
    CR₂ (arcCoeff φ n) z = arcError φ n z := by
  have t := (((iter_smooth a n).differentiable (by simp) z.re).hasDerivAt.div_const
    (n.factorial:ℂ)).hasFDerivAt.comp z Complex.reCLM.hasFDerivAt
  change CR₂ ((fun t => iteratedDeriv n φ t / (n.factorial : ℂ)) ∘ Complex.re) z = _
  rw [CR₂,t.fderiv]
  simp [arcError,iteratedDeriv_succ]

end Welding
end
end ANNS.ChapterIII.Dynamics
