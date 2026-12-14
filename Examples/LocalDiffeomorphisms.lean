import ANNS.ChapterI.LocalDiffeomorphismCurrents

/-! I.8.53: actual LF pullback requires smoothness only on the open domains. -/

open ANNS
open scoped ContDiff
noncomputable section

variable (e : OpenPartialHomeomorph (Fin 2 → ℝ) (Fin 2 → ℝ))
    (he : ContDiffOn ℝ ∞ e e.source) (hi : ContDiffOn ℝ ∞ e.symm e.target)

example (p : ℕ) : CompactDeRham.Space (F := ℂ) (LocalDiffeomorphism.target e) p ≃L[ℂ]
    CompactDeRham.Space (F := ℂ) (LocalDiffeomorphism.source e) p :=
  LocalDiffeomorphism.testContinuousEquiv e he hi p

example (p : ℕ) : EuclideanCurrents.Cohomology (F := ℂ) (LocalDiffeomorphism.source e) p ≃ₗ[ℂ]
    EuclideanCurrents.Cohomology (F := ℂ) (LocalDiffeomorphism.target e) p :=
  LocalDiffeomorphism.currentCohomologyEquiv e he hi p

example (p : ℕ) (η : CompactDeRham.Space (F := ℂ) (LocalDiffeomorphism.target e) p) :
    LocalDiffeomorphism.testPullback e he (p+1) (CompactDeRham.d (LocalDiffeomorphism.target e) p η)=
      CompactDeRham.d (LocalDiffeomorphism.source e) p (LocalDiffeomorphism.testPullback e he p η) :=
  LocalDiffeomorphism.testPullback_d e he p η
