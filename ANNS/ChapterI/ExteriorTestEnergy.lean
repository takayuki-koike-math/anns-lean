module

public import ANNS.ChapterI.ExteriorCoefficientEnergy
public import ANNS.ChapterI.ExteriorTestCodifferential

/-! # Hermitian adjoints and Hodge energy on the actual LF test-form complex

The operators are the existing continuous LF maps. The integral pairing is
the actual positive coefficient Hermitian pairing for the constant basis metric.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Module MeasureTheory TopologicalSpace
open scoped ContDiff Classical ComplexConjugate Distributions

namespace ANNS.ExteriorSymbol
open ExteriorDerivative

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] (b : Basis ι ℝ E)
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (U : Opens E) (p : ℕ)

def testPair (a c : Tests E ℂ p U) : ℂ :=
  ∫ x,coefficientPair b p (a x) (c x) ∂μ

theorem testPair_integrable (a c : Tests E ℂ p U) :
    Integrable (fun x ↦ coefficientPair b p (a x) (c x)) μ :=
  CompactBilinearAdjoint.integrable μ (coefficientPairBilinear b p)
    a.contDiff.continuous c.contDiff.continuous c.hasCompactSupport

omit [FiniteDimensional ℝ E] [BorelSpace E] [Measure.IsAddHaarMeasure μ] in
theorem testPair_conj_symm (a c : Tests E ℂ p U) :
    conj (testPair b μ U p a c)=testPair b μ U p c a := by
  unfold testPair
  rw [← integral_conj]
  exact integral_congr_ae (Filter.Eventually.of_forall (fun x ↦ coefficientPair_conj_symm b p _ _))

theorem testPair_add_left (a₁ a₂ c : Tests E ℂ p U) :
    testPair b μ U p (a₁+a₂) c=testPair b μ U p a₁ c+testPair b μ U p a₂ c := by
  change (∫ x,coefficientPair b p (a₁ x+a₂ x) (c x) ∂μ)=_
  simp_rw [coefficientPair_add_left]
  exact integral_add (testPair_integrable b μ U p a₁ c) (testPair_integrable b μ U p a₂ c)

theorem testPair_nonneg (a : Tests E ℂ p U) : 0 ≤ (testPair b μ U p a a).re := by
  unfold testPair
  rw [← RCLike.re_eq_complex_re,← integral_re (testPair_integrable b μ U p a a)]
  exact integral_nonneg (fun x ↦ coefficientPair_self_nonneg b p _)

theorem testD_adjoint (a : Tests E ℂ p U) (c : Tests E ℂ (p+1) U) :
    testPair b μ U (p+1) (testD E ℂ p U a) c=
      testPair b μ U p a (testCodifferential U b p c) := by
  unfold testPair
  simp_rw [testD_apply,testCodifferential_apply]
  exact extDeriv_formal_adjoint b p μ a.contDiff c.contDiff c.hasCompactSupport

theorem testCodifferential_adjoint (c : Tests E ℂ (p+1) U) (a : Tests E ℂ p U) :
    testPair b μ U p (testCodifferential U b p c) a=
      testPair b μ U (p+1) c (testD E ℂ p U a) := by
  have h := congrArg (starRingEnd ℂ) (testD_adjoint b μ U p a c)
  rw [testPair_conj_symm,testPair_conj_symm] at h
  exact h.symm

omit p in
theorem testLaplace_energy_zero (a : Tests E ℂ 0 U) :
    testPair b μ U 0 (testLaplace U b 0 a) a=
      testPair b μ U 1 (testD E ℂ 0 U a) (testD E ℂ 0 U a) :=
  testCodifferential_adjoint b μ U 0 (testD E ℂ 0 U a) a

theorem testLaplace_energy_succ (a : Tests E ℂ (p+1) U) :
    testPair b μ U (p+1) (testLaplace U b (p+1) a) a=
      testPair b μ U (p+2) (testD E ℂ (p+1) U a) (testD E ℂ (p+1) U a)+
        testPair b μ U p (testCodifferential U b p a) (testCodifferential U b p a) := by
  change testPair b μ U (p+1)
    (testCodifferential U b (p+1) (testD E ℂ (p+1) U a)+
      testD E ℂ p U (testCodifferential U b p a)) a=_
  rw [testPair_add_left]
  exact congrArg₂ (fun z w : ℂ ↦ z+w)
    (testCodifferential_adjoint b μ U (p+1) (testD E ℂ (p+1) U a) a)
    (testD_adjoint b μ U p (testCodifferential U b p a) a)

theorem testLaplace_energy_nonneg (a : Tests E ℂ p U) :
    0 ≤ (testPair b μ U p (testLaplace U b p a) a).re := by
  cases p with
  | zero => rw [testLaplace_energy_zero]; exact testPair_nonneg b μ U 1 _
  | succ p =>
    rw [testLaplace_energy_succ,Complex.add_re]
    exact add_nonneg (testPair_nonneg b μ U (p+2) _) (testPair_nonneg b μ U p _)

end ANNS.ExteriorSymbol
