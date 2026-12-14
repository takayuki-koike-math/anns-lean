import ANNS.ChapterI.ExteriorTestHarmonic

open Module MeasureTheory TopologicalSpace ANNS.ExteriorSymbol ANNS.ExteriorDerivative
open scoped ContDiff Distributions
noncomputable section

variable {n p : ℕ} (b : Basis (Fin n) ℝ (Fin n → ℝ))
    (U : Opens (Fin n → ℝ))

example (a : Tests (Fin n → ℝ) ℂ p U) (c : Tests (Fin n → ℝ) ℂ (p+1) U) :
    testPair b volume U (p+1) (testD (Fin n → ℝ) ℂ p U a) c=
      testPair b volume U p a (testCodifferential U b p c) :=
  testD_adjoint b volume U p a c

example (a : Tests (Fin n → ℝ) ℂ (p+1) U) :
    testPair b volume U (p+1) (testLaplace U b (p+1) a) a=
      testPair b volume U (p+2) (testD (Fin n → ℝ) ℂ (p+1) U a) (testD (Fin n → ℝ) ℂ (p+1) U a)+
        testPair b volume U p (testCodifferential U b p a) (testCodifferential U b p a) :=
  testLaplace_energy_succ b volume U p a

example (a : Tests (Fin n → ℝ) ℂ (p+1) U) :
    testLaplace U b (p+1) a=0 ↔
      testD (Fin n → ℝ) ℂ (p+1) U a=0 ∧ testCodifferential U b p a=0 :=
  testLaplace_harmonic_succ b volume U p a
