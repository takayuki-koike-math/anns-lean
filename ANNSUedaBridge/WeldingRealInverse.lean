module

public import ANNSUedaBridge.WeldingTraceLimit

/-! # ANNS III.3.11. Smooth local inversion at a conformal first jet. -/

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

theorem real_inverse (a : ContDiffAt ℝ N F x) (b : HasDerivAt F d x)
    (hd : d ≠ 0) (n : N ≠ 0) :
    ∃ L : ℂ → ℂ, ContDiffAt ℝ N L (F x) ∧ L (F x) = x ∧
      (∀ᶠ z in 𝓝 x, L (F z) = z) ∧ (∀ᶠ w in 𝓝 (F x), F (L w) = w) := by
  let u := ((1 : ℂ →L[ℂ] ℂ).smulRight d).restrictScalars ℝ
  have i : LinearMap.ker u.toLinearMap = ⊥ := by
    apply LinearMap.ker_eq_bot.mpr
    intro s t e
    exact mul_right_cancel₀ hd (show s * d = t * d from e)
  have j : LinearMap.range u.toLinearMap = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro s
    exact ⟨s/d,div_mul_cancel₀ s hd⟩
  let A := ContinuousLinearEquiv.ofBijective u i j
  have v : HasFDerivAt F (A : ℂ →L[ℝ] ℂ) x := b.hasFDerivAt.restrictScalars ℝ
  have w := a.hasStrictFDerivAt v n
  exact ⟨_,a.to_localInverse v n,w.localInverse_apply_image,
    w.eventually_left_inverse,w.eventually_right_inverse⟩

/-- Boundary jets are allowed to depend on the order, with equality only
on a one-sided open germ. -/
def ConformalUpTo (h : ℂ → ℂ) (U : Set ℂ) (x : ℂ) : Prop :=
  ∀ n : ℕ, ∃ (F : ℂ → ℂ) (d : ℂ), d ≠ 0 ∧
    ContDiffAt ℝ (n + 1 : ℕ) F x ∧ HasDerivAt F d x ∧ F =ᶠ[𝓝[U] x] h

end Welding
end
end ANNS.ChapterIII.Dynamics
