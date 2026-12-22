module

public import ANNSUedaBridge.HermanScale

/-! # ANNS III.3.13. Vanishing strict derivative of the rescaled right-hand side. -/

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

variable {δ : ℂ} {r : ℝ} {U : Set H} {T : H → H}

abbrev Params := ℂ × H

def arg (u : Params) : H := u.1 • lower (show 3 ≤ 4 by decide) u.2

@[simp] theorem arg_zero (b : H) : arg (0,b) = 0 := by simp [arg]

def portion (p : Schroeder.Series) (u : Params) : H :=
  let m := mul (show 0 < 3 by decide)
  let d := differentiate 3 u.2
  m (substitute (show 0 < 3 by decide) p (arg u)) (m d d)

/-- The right hand side for z ↦ δ⁻¹ f(δ z). -/
def rhs (p : Schroeder.Series) (u : Params) : H := u.1^2 • portion p u

@[simp] theorem rhs_zero (p : Schroeder.Series) (b : H) : rhs p (0,b) = 0 := by
  simp [rhs]

theorem strict_arg (b : H) :
    ∃ L : Params →L[ℂ] H, HasStrictFDerivAt arg L (0,b) := by
  have m := (lower (show 3 ≤ 4 by decide)).hasStrictFDerivAt.comp
    ((0:ℂ),b) hasStrictFDerivAt_snd
  exact ⟨_,(hasStrictFDerivAt_fst (𝕜:=ℂ)).smul m⟩

theorem strict_portion (hp : 0 < p.radius) (b : H) :
    ∃ L : Params →L[ℂ] H, HasStrictFDerivAt (portion p) L (0,b) := by
  have m := (differentiate 3).hasStrictFDerivAt.comp ((0:ℂ),b) hasStrictFDerivAt_snd
  obtain ⟨_,q⟩ := strict_arg b
  have t : AnalyticAt ℂ (substitute (show 0 < 3 by decide) p) (arg (0,b)) := by
    rw [arg_zero]
    exact substitute_analytic _ hp
  exact ⟨_,strict_mul (show 0 < 3 by decide) (t.hasStrictFDerivAt.comp _ q)
    (strict_mul (show 0 < 3 by decide) m m)⟩

theorem strict_rhs (hp : 0 < p.radius) (b : H) :
    HasStrictFDerivAt (rhs p) (0 : Params →L[ℂ] H) (0,b) := by
  obtain ⟨_,t⟩ := strict_portion hp b
  have e := hasStrictFDerivAt_fst (p:=((0:ℂ),b)) (𝕜:=ℂ)
  have r : rhs p = (Prod.fst * Prod.fst : Params → ℂ) • portion p := by
    funext x
    simp [rhs,pow_two]
  rw [r]
  refine replaceStrict ((e.mul e).smul t) ?_
  apply ContinuousLinearMap.ext
  intro x
  simp

end Schwarzian.Space
end
end ANNS.ChapterIII.Dynamics
