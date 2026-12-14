module

public import ANNS.ChapterI.FlowSmoothContinuation

/-! # ANNS I.4.17–I.4.19: unconditional regularity of local flows

The positive finite-order autonomous version of Lee D.5 is proved via
nonlinear superposition on continuous curves, the Picard integral equation,
the implicit-function theorem, and continuation along the time interval.
The former explicit proposition is retained as a named specification, now
inhabited by a theorem. The numbered results require no regularity input.
-/

@[expose] public section

open Set Function
open scoped ContDiff

namespace ANNS.Inputs

/-- [Lee-Jo2, Theorem D.5], positive finite-order version for autonomous vector fields.
Source: Introduction to Smooth Manifolds, 2nd ed., p. 667 (local PDF p. 681).
For k ≥ 1 local Lipschitz continuity follows from Ck regularity. Finite-dimensional
real normed spaces are equivalent to the source's coordinate spaces R^n.
This specification is proved by `ANNS.Inputs.flowRegularity` below. -/
def FlowRegularity (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ (U V : Set E) (ε : ℝ) (v : E → E) (φ : ℝ → E → E),
    ContDiffOn ℝ k v U → LocalFlows.IsTimeFlow v U V ε φ →
      ContDiffOn ℝ k (uncurry φ) (Ioo (-ε) ε ×ˢ V)

/-- Lee D.5 in exactly the positive finite-order autonomous form used by ANNS. -/
theorem flowRegularity (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : FlowRegularity E := by
  intro k hk U V ε v φ hv hφ
  exact hφ.contDiffOn hk hv

end ANNS.Inputs

namespace ANNS.ChapterI

/-- ANNS Theorem I.4.17, with joint regularity proved internally.
The constructed family works for every positive finite order of regularity of v. -/
theorem theorem_4_17 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {U : Set E} (hU : IsOpen U) {v : E → E} (hv : ContDiffOn ℝ 1 v U) {x₀ : E} (hx₀ : x₀ ∈ U) :
    ∃ ε V φ, x₀ ∈ V ∧ LocalFlows.IsLocalFlow v U V ε φ ∧
      (∀ η W ψ, LocalFlows.IsTimeFlow v U W η ψ →
        ∀ x ∈ V ∩ W, ∀ t ∈ Ioo (-min ε η) (min ε η), φ t x = ψ t x) ∧
      ∀ k : ℕ, 0 < k → ContDiffOn ℝ k v U → ContDiffOn ℝ k (uncurry φ) (Ioo (-ε) ε ×ˢ V) := by
  obtain ⟨ε, V, φ, hx, hφ⟩ := LocalFlows.exists_timeFlow hU hv hx₀
  have hc := Inputs.flowRegularity E 1 (by norm_num) U V ε v φ hv hφ
  exact ⟨ε, V, φ, hx, ⟨hφ, hc.differentiableOn one_ne_zero⟩,
    fun _ _ _ hψ => hφ.unique hψ hv, fun k hk hvk => Inputs.flowRegularity E k hk U V ε v φ hvk hφ⟩

/-- ANNS Corollary I.4.19. Smoothness follows from the proved finite-order
regularity theorem; the local group law follows from uniqueness. -/
theorem corollary_4_19 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {U : Set E} (hU : IsOpen U) {v : E → E} (hv : ContDiffOn ℝ ∞ v U) {x₀ : E} (hx₀ : x₀ ∈ U) :
    ∃ ε V φ, x₀ ∈ V ∧ LocalFlows.IsLocalFlow v U V ε φ ∧
      ContDiffOn ℝ ∞ (uncurry φ) (Ioo (-ε) ε ×ˢ V) ∧
      (∀ η W ψ, LocalFlows.IsTimeFlow v U W η ψ →
        ∀ x ∈ V ∩ W, ∀ t ∈ Ioo (-min ε η) (min ε η), φ t x = ψ t x) ∧
      ∀ s ∈ Ioo (-ε) ε, ∀ t ∈ Ioo (-ε) ε, ∀ x ∈ V,
        s + t ∈ Ioo (-ε) ε → φ s x ∈ V → φ t (φ s x) = φ (s + t) x := by
  have hv1 : ContDiffOn ℝ 1 v U := hv.of_le (by simp)
  obtain ⟨ε, V, φ, hx, hφ, huniq, hreg⟩ := theorem_4_17 hU hv1 hx₀
  have hc : ContDiffOn ℝ ∞ (uncurry φ) (Ioo (-ε) ε ×ˢ V) := by
    rw [contDiffOn_infty]
    intro k
    cases k with
    | zero => exact (hreg 1 (by norm_num) hv1).of_le (by norm_num)
    | succ k => exact hreg (k + 1) (Nat.succ_pos _) (hv.of_le (by simp))
  exact ⟨ε, V, φ, hx, hφ, hc, huniq,
    fun _ hs _ ht _ hxx hst hsx => hφ.toIsTimeFlow.add hv1 hs ht hst hxx hsx⟩

/-- ANNS Mini-Exercise I.4.18 with the full joint-differentiability requirement of
Definition I.4.16. The unconditional time-differentiable construction is
`miniExercise_4_18_time`; the joint-regularity upgrade is now proved,
following the role of Lee D.5 in Appendix p. 814. -/
theorem miniExercise_4_18 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {U : Set E} (hU : IsOpen U) {v : E → E} (hv : ContDiffOn ℝ 1 v U) {x₀ : E} (hx₀ : x₀ ∈ U) :
    ∃ ε V φ, x₀ ∈ V ∧ LocalFlows.IsLocalFlow v U V ε φ ∧
      ∀ η W ψ, LocalFlows.IsTimeFlow v U W η ψ →
        ∀ x ∈ V ∩ W, ∀ t ∈ Ioo (-min ε η) (min ε η), φ t x = ψ t x := by
  obtain ⟨ε, V, φ, hx, hφ, huniq, _⟩ := theorem_4_17 hU hv hx₀
  exact ⟨ε, V, φ, hx, hφ, huniq⟩

end ANNS.ChapterI
