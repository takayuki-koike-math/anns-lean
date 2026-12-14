module

import ANNS.ChapterI.CWCech

/-! ANNS I.7.20, I.7.24 from the given simplicial CW structure. -/

noncomputable section
open ANNS

open Set Topology SimplicialStars.Cells

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
  (T : Structure X)

example : X ≃ₜ SimplicialStars.realization T.complex := T.homeomorph

example : LocallyFinite T.U := T.star_finite

example (G : Type*) [AddCommGroup G] (q : ℕ) :
    AlgebraicTopology.SingularCohomology X G q ≃ₗ[ℤ]
      Integral.CechComplexCoefficients.Cohomology T.U G q :=
  T.singularCechEquiv G q
