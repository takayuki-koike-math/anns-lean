module

import ANNS.ChapterI.FrechetDualDimensions
import ANNS.ChapterI.SignedDualCohomology
import ANNS.ChapterI.FrechetZeroDuality

/-! The finite-dimensional entry point discharges Hausdorffness internally.
Opposite degree signs do not change either quotient or its evaluation. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open ANNS.TopologicalCohomology

example : Function.Bijective (zeroDualPairing (0 : ℂ →L[ℂ] ℂ) (-1)) :=
  (finiteNextZeroDualityEquiv (0 : ℂ →L[ℂ] ℂ) (0 : ℂ →L[ℂ] ℂ) (by simp)
    (-1) (neg_ne_zero.mpr one_ne_zero)).bijective

example : Function.Bijective (iota (0 : ℂ →L[ℂ] ℂ) (0 : ℂ →L[ℂ] ℂ) (by simp)) :=
  iota_bijective_of_next_finite 0 0 (0 : ℂ →L[ℂ] ℂ) (by simp) (by simp)

example : Module.finrank ℂ (DualCohomology (0 : ℂ →L[ℂ] ℂ) (0 : ℂ →L[ℂ] ℂ) (by simp))=
    Module.finrank ℂ (Cohomology (0 : ℂ →L[ℂ] ℂ) (0 : ℂ →L[ℂ] ℂ) (by simp)) :=
  dual_cohomology_finrank 0 0 (0 : ℂ →L[ℂ] ℂ) (by simp) (by simp)

example (T : signedCycles (0 : ℂ →L[ℂ] ℂ) (-1)) (η : (0 : ℂ →L[ℂ] ℂ).ker) :
    signedPairing (0 : ℂ →L[ℂ] ℂ) (0 : ℂ →L[ℂ] ℂ) (by simp) (-1) 1
      (neg_ne_zero.mpr one_ne_zero) one_ne_zero (Submodule.Quotient.mk T) (Submodule.Quotient.mk η)=
        T.val η.val := rfl
