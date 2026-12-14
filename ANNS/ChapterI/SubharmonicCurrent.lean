module

public import ANNS.ChapterI.SubharmonicZeros
public import Mathlib.Analysis.Distribution.TestFunction

/-! # ANNS I.9.5 — the actual continuous divisor current on smooth test functions
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Metric
open scoped Classical

namespace ANNS.OneVariable

open TopologicalSpace

def compactEvaluation (K : Compacts ℂ) (x : ℂ) :
    ContDiffMapSupportedIn ℂ ℂ ⊤ K →L[ℂ] ℂ :=
  (BoundedContinuousFunction.evalCLM ℂ x).comp
    (ContDiffMapSupportedIn.toBoundedContinuousFunctionCLM ℂ)

variable {Ω : Opens ℂ} {f : ℂ → ℂ} {p : ℂ}
    (hf : AnalyticOnNhd ℂ f Ω) (hΩ : IsConnected (Ω : Set ℂ))
    (hp : p ∈ Ω) (hn : f p ≠ 0)

/-- The right hand side of (58) is a continuous complex-linear functional.
On each fixed compact support this is a finite linear combination of evaluations. -/
def divisorCurrent : StrongDual ℂ (TestFunction Ω ℂ ⊤) :=
  TestFunction.limitCLM ℂ (fun φ ↦ sumDirac f φ)
    (fun K hK ↦ ∑ x ∈ (zeros_finite hf hΩ hp hn K.isCompact hK).toFinset,
      (multiplicity f x : ℂ) • compactEvaluation K x)
    (by
      intro K hK φ
      rw [sum_apply]
      simp only [smul_apply,smul_eq_mul]
      exact dirac_compact hf hΩ hp hn K.isCompact hK φ.support_subset)

theorem divisorCurrent_apply (φ : TestFunction Ω ℂ ⊤) :
    divisorCurrent hf hΩ hp hn φ = ∑' x,(multiplicity f x : ℂ) * φ x := rfl

theorem divisorCurrent_finite (φ : TestFunction Ω ℂ ⊤) :
    divisorCurrent hf hΩ hp hn φ =
      ∑ x ∈ (zeros_finite hf hΩ hp hn φ.hasCompactSupport.isCompact φ.tsupport_subset).toFinset,
        (multiplicity f x : ℂ) * φ x :=
  dirac_compact hf hΩ hp hn φ.hasCompactSupport.isCompact φ.tsupport_subset subset_closure

theorem divisorCurrent_nonnegative (φ : TestFunction Ω ℂ ⊤)
    (hφ : ∀ z ∈ Ω,0 ≤ (φ z).re) : 0 ≤ (divisorCurrent hf hΩ hp hn φ).re := by
  rw [divisorCurrent_finite,Complex.re_sum]
  apply Finset.sum_nonneg
  intro x hx
  have h := (zeros_finite hf hΩ hp hn φ.hasCompactSupport.isCompact φ.tsupport_subset).mem_toFinset.mp hx
  simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero]
  exact mul_nonneg (by positivity) (hφ x (φ.tsupport_subset h.1))

end ANNS.OneVariable
