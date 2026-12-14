import ANNS.ChapterI.SingularTriangulatedCech

/-! Ordinary singular cohomology from actual open-cover subdivision. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory

universe u v w
variable (X : Type u) [TopologicalSpace X] {κ : Type v} (U : κ → Set X)
    (hU : ∀ i,IsOpen (U i)) (hcover : ∀ x,∃ i,x ∈ U i)
    (F : Type w) [AddCommGroup F] [Module ℂ F]

example (n : ℕ) : Function.Bijective (ANNS.SmallSingular.ordinaryRestriction X U F n) :=
  ANNS.SmallSingular.ordinaryRestriction_bijective_of_openCover X U hU hcover F n

example (hgood : ∀ q (t : Fin (q+1) → κ),(⋂ i,U (t i)).Nonempty → ContractibleSpace (⋂ i,U (t i)))
    (n : ℕ) : ANNS.AlgebraicTopology.SingularCohomology X F n ≃ₗ[ℂ]
      ANNS.CechComplexCoefficients.Cohomology U F n :=
  ANNS.SmallSingular.goodOpenCoverOrdinaryCechEquiv X U hU hcover F hgood n

example (T : ANNS.SimplicialStars.Triangulation X κ) (n : ℕ) :
    ANNS.AlgebraicTopology.SingularCohomology X F n ≃ₗ[ℂ]
      ANNS.CechComplexCoefficients.Cohomology T.openStar F n :=
  T.ordinaryCechEquiv F n
