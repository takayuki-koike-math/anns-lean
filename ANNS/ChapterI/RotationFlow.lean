module

public import ANNS.ChapterI.LocalFlows
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # ANNS I.4.20: the rotation flow

The explicit formula is checked directly, including joint smoothness.
It does not use the external general ODE regularity input.
-/

@[expose] public section

open Set Function
open scoped ContDiff

namespace ANNS.RotationFlow

def field (p : ℝ × ℝ) : ℝ × ℝ := (-p.2, p.1)

noncomputable def flow (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos t * p.1 - Real.sin t * p.2, Real.sin t * p.1 + Real.cos t * p.2)

theorem flow_zero (p : ℝ × ℝ) : flow 0 p = p := by ext <;> simp [flow]

theorem contDiff_field : ContDiff ℝ ∞ field := by unfold field; fun_prop

theorem contDiff_flow : ContDiff ℝ ∞ (uncurry flow) := by unfold uncurry flow; fun_prop

theorem hasDerivAt_flow (p : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun s => flow s p) (field (flow t p)) t := by
  convert (((Real.hasDerivAt_cos t).mul_const p.1).sub ((Real.hasDerivAt_sin t).mul_const p.2)).prodMk
    (((Real.hasDerivAt_sin t).mul_const p.1).add ((Real.hasDerivAt_cos t).mul_const p.2)) using 1
  · rfl
  · ext <;> dsimp [flow, field] <;> ring

theorem flow_add (s t : ℝ) (p : ℝ × ℝ) : flow t (flow s p) = flow (s + t) p := by
  ext <;> dsimp [flow] <;> rw [Real.cos_add, Real.sin_add] <;> ring

theorem isLocalFlow {ε : ℝ} (hε : 0 < ε) :
    LocalFlows.IsLocalFlow field univ univ ε flow where
  time_pos := hε
  open_target := isOpen_univ
  open_domain := isOpen_univ
  domain_subset := Subset.rfl
  initial := fun x _ => flow_zero x
  mapsTo := fun _ _ _ _ => mem_univ _
  hasDeriv := fun x _ t _ => hasDerivAt_flow x t
  differentiable := (contDiff_flow.differentiable (by simp)).differentiableOn

/-- The explicit flow is the unique flow on every common time interval. -/
theorem unique {V : Set (ℝ × ℝ)} {ε η : ℝ} (hε : 0 < ε) {ψ : ℝ → (ℝ × ℝ) → ℝ × ℝ}
    (hψ : LocalFlows.IsTimeFlow field univ V η ψ) :
    ∀ x ∈ V, ∀ t ∈ Ioo (-min ε η) (min ε η), flow t x = ψ t x := by
  intro x hx t ht
  exact (isLocalFlow hε).toIsTimeFlow.unique hψ (contDiff_field.of_le (by simp)).contDiffOn
    x ⟨mem_univ x, hx⟩ t ht

end ANNS.RotationFlow

namespace ANNS.ChapterI

/-- ANNS Mini-Exercise I.4.20: the displayed rotation formula gives the global smooth flow. -/
theorem miniExercise_4_20 :
    ContDiff ℝ ∞ (uncurry RotationFlow.flow) ∧
      (∀ p, RotationFlow.flow 0 p = p) ∧
      (∀ p t, HasDerivAt (fun s => RotationFlow.flow s p)
        (RotationFlow.field (RotationFlow.flow t p)) t) ∧
      ∀ s t p, RotationFlow.flow t (RotationFlow.flow s p) = RotationFlow.flow (s + t) p :=
  ⟨RotationFlow.contDiff_flow, RotationFlow.flow_zero, RotationFlow.hasDerivAt_flow, RotationFlow.flow_add⟩

end ANNS.ChapterI
