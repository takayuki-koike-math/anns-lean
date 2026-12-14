module

import ANNS.ChapterI.CubeCurrentCohomology

/-! Using I.8.52 for arbitrary currents on LF test forms. Test degree one
in dimension two represents geometric current degree one. -/

noncomputable section
open ANNS ANNS.CompactCube ANNS.ExteriorDerivative

example (T : Current ℂ 2 1) (hT : CurrentClosed ℂ 2 1 T) :
    ∃ S : Current ℂ 2 2,currentD (Model 2) ℂ 1 0 (domain 2) S=T :=
  signed_current_primitive_off_top ℂ 2 1 0 T (by decide) hT

example : Subsingleton (CurrentCohomology ℂ 3 1) :=
  currentCohomology_off_top ℂ 3 1 (by decide)

example : CurrentCohomology ℂ 3 3 ≃ₗ[ℂ] ℂ := topCurrentCohomologyEquiv 3

example (T : Current ℂ 2 2) (hT : CurrentClosed ℂ 2 2 T) :
    (∃ S : Current ℂ 2 3,currentBoundary ℂ 2 2 S=T) ↔ T (topTest ℂ 2 1)=0 :=
  top_current_exact_iff 2 T hT
