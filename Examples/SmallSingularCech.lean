import ANNS.ChapterI.SmallSingularCechComparison

/-! Actual small-singular and ordinary-singular entry points are distinct. -/

open CategoryTheory
open scoped Simplicial
noncomputable section

universe u v w
variable (X : Type u) [TopologicalSpace X] {κ : Type v} (U : κ → Set X)
    (F : Type w) [AddCommGroup F] [Module ℂ F]

example (n : ℕ) :
    ANNS.SimplicialCochains.Cohomology (TopCat.toSSet.obj (TopCat.of X)) F n ≃ₗ[ℂ]
      ANNS.AlgebraicTopology.SingularCohomology X F n :=
  ANNS.AlgebraicTopology.singularFunctionCohomologyEquiv X F n

example (hU : ∀ q (t : Fin (q+1) → κ),(⋂ i,U (t i)).Nonempty → ContractibleSpace (⋂ i,U (t i)))
    (n : ℕ) :
    ANNS.SimplicialCochains.Cohomology (ANNS.SmallSingular.cover X U : SSet) F n ≃ₗ[ℂ]
      ANNS.CechComplexCoefficients.Cohomology U F n :=
  ANNS.SmallSingular.goodCoverCechEquiv X U F hU n

example (p q : ℕ) (c : ANNS.CechSimplicial.Cochain (ANNS.SmallSingular.inSubset X ∘ U) F p (q+1))
    (hc : ANNS.CechSimplicial.coboundary (ANNS.SmallSingular.inSubset X ∘ U) F p (q+1) c=0) :
    ANNS.CechSimplicial.coboundary (ANNS.SmallSingular.inSubset X ∘ U) F p q
      (ANNS.CechSimplicial.rowPrimitive (ANNS.SmallSingular.inSubset X ∘ U) F p q c)=c :=
  ANNS.CechSimplicial.coboundary_rowPrimitive (ANNS.SmallSingular.inSubset X ∘ U) F p q c hc
