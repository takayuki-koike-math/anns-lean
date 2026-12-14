module

public import ANNS.ChapterI.ContinuationPolarization

/-! # A strictly negative scalar symbol forces a common real symmetric leading matrix
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace ANNS.ScalarPrincipal
open SmoothFields SmoothPartials CoordinatePDE EllipticLocal

variable {n r : ℕ} {A : Coefficients n r 2} {x : Chart n} {U : Set (Chart n)}
    {f : Chart n → Fiber r}

def NegativeScalar (A : Coefficients n r 2) (x : Chart n) : Prop :=
  ∀ ξ : Chart n,ξ ≠ 0 → ∃ c : ℝ,0 < c ∧
    ∀ v,symbol A x (realCovector ξ) v = (-c) • v

theorem symbol_entries {c : ℝ} {ξ : Chart n}
    (h : ∀ v,symbol A x (realCovector ξ) v = (-c) • v) (p q : Fin r) :
    symbolMatrix A x (realCovector ξ) p q = if p = q then -(c:ℂ) else 0 := by
  have h' := congrFun (h (Pi.single q 1)) p
  simpa [symbol,Matrix.toLin'_apply,Matrix.mulVec,dotProduct,Pi.single_apply,mul_ite,
    Pi.smul_apply,Complex.real_smul] using h'

theorem scalar_entries (h : NegativeScalar A x) (ξ : Chart n) :
    ∃ c : ℝ,∀ p q,symbolMatrix A x (realCovector ξ) p q = if p = q then -(c:ℂ) else 0 := by
  by_cases hz : ξ = 0
  · refine ⟨0,fun p q ↦ ?_⟩
    simp [hz,symbol_top,quadratic]
  obtain ⟨c,_,hc⟩ := h _ hz
  exact ⟨c,symbol_entries hc⟩

def leading (A : Coefficients n r 2) (o : Fin r) (x : Chart n) (i j : Fin n) :=
  -(topMatrix A x o o i j).re

theorem diag (h : NegativeScalar A x) (o p q : Fin r) (i j : Fin n) :
    topMatrix A x p q i j = if p = q then -(leading A o x i j : ℂ) else 0 := by
  obtain ⟨s,hs⟩ := scalar_entries h (unit i + unit j)
  obtain ⟨t,ht⟩ := scalar_entries h (unit i)
  obtain ⟨u,hu⟩ := scalar_entries h (unit j)
  by_cases he : p = q
  · simp [leading,polarization,hs,ht,hu,he]
  · simp [polarization,hs,ht,hu,he]

theorem positive (h : NegativeScalar A x) (o : Fin r) (ξ : Chart n) (hξ : ξ ≠ 0) :
    0 < ∑ i,∑ j,leading A o x i j * ξ i * ξ j := by
  obtain ⟨c,hc,hs⟩ := h ξ hξ
  have he := symbol_entries hs o o
  rw [symbol_top,ite_eq_left rfl] at he
  have he' := congrArg Complex.re he
  simp only [quadratic,diag h o,ite_true,Complex.re_sum,Complex.neg_re,
    neg_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,
    Finset.sum_neg_distrib] at he'
  simp only [mul_assoc]
  linarith

end ANNS.ScalarPrincipal
