module

public import ANNSUedaBridge.WeldingTransformTest

/-! # ANNS III.3.11. The Cauchy transform solves the weak equation for continuous compact data. -/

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

open MeasureTheory
open ANNS.ChapterII.CauchyOperator
open ANNS.ChapterIII.Uniformization.Planar
open scoped ENNReal
variable {D : Set ℂ} {u : ℂ → ℝ}

/-- Weak form of ∂x f + i ∂y f = g. The tests are compactly supported
inside the indicated open set. -/
def SolvesOn (f g : ℂ → ℂ) (D : Set ℂ) : Prop :=
  ∀ F : ℂ → ℂ, ContDiff ℝ ∞ F → HasCompactSupport F → tsupport F ⊆ D →
    (∫ z, f z * CR₂ F z) = - ∫ z, F z * g z

theorem solveCR_weak (i : Continuous G) (j : HasCompactSupport G) (D : Set ℂ) :
    SolvesOn (solveCR G) G D := by
  intro F a b _
  obtain ⟨c,k⟩ := CR₂_test a b
  have v := transform_swap c k i j
  simp_rw [transform_CR₂ a b, mul_assoc (2 * Real.pi : ℂ), integral_const_mul] at v
  have h : (2 * Real.pi : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  simp only [solveCR,mul_assoc (2 * Real.pi : ℂ)⁻¹,integral_const_mul,v,mul_neg,inv_mul_cancel_left₀ h]

theorem SolvesOn.localize (a : SolvesOn f g D) (i : U ⊆ D) (e : EqOn h g U) :
    SolvesOn f h U := by
  intro F c b r
  rw [a _ c b (r.trans i)]
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  by_cases t : F z = 0
  · simp [t]
  rw [e (r (subset_tsupport F t))]

theorem CR₂_real (a : ContDiff ℝ ∞ u) (z : ℂ) :
    CR₂ (Complex.ofReal ∘ u) z = conj (grad u z) := by
  have b := Complex.ofRealCLM.hasFDerivAt.comp z ((a.differentiable (by simp)) z).hasFDerivAt
  change CR₂ (Complex.ofRealCLM ∘ u) z = _
  rw [CR₂,b.fderiv,grad]
  apply Complex.ext <;> simp [encode]

end Welding
end
end ANNS.ChapterIII.Dynamics
