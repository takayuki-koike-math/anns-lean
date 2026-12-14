module

public import ANNS.ChapterI.IntegralCechSimplicialCoefficients
public import ANNS.ChapterI.IntegralSmallSingularCechComparison

/-! # The actual good-cover comparison is natural in arbitrary abelian coefficients

Both normalized edge maps commute with postcomposition on coefficients.
The proved total-complex comparison therefore gives the same naturality
on the original unrestricted Cech quotient.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
open CategoryTheory

namespace ANNS.Integral.CechSimplicial

universe u v w z
variable {X : SSet.{u}} {κ : Type v} (U : κ → X.Subcomplex)
    {F : Type w} {G : Type z} [AddCommGroup F] [AddCommGroup G] (f : F →ₗ[ℤ] G)

theorem unionGradedCohomologyEquiv_coefficient (q : ℕ)
    (x : SimplicialCochains.Cohomology (union U : SSet) F q) :
    (coefficientHom U f).transpose.edgeMap q (unionGradedCohomologyEquiv U F q x)=
      unionGradedCohomologyEquiv U G q (SimplicialCochains.coefficientCohomology _ f q x) := by
  refine Quotient.inductionOn x ?_
  intro a
  apply congrArg ((signedDiagram U G).transpose.edge.classOf (signedDiagram U G).transpose.d_square q)
  apply Subtype.ext
  change (coefficientHom U f).transpose.ambient (unionGradedEquiv U F q a.val).val=
    (unionGradedEquiv U G q (SimplicialCochains.coefficientMap _ f q a.val)).val
  rw [unionGradedEquiv_apply,unionGradedEquiv_apply,FirstQuadrant.Hom.ambient_single]
  rfl

theorem unionTotalEquiv_coefficient (q : ℕ)
    (x : SimplicialCochains.Cohomology (union U : SSet) F q) :
    (coefficientHom U f).totalMap q (unionTotalEquiv U F q x)=
      unionTotalEquiv U G q (SimplicialCochains.coefficientCohomology _ f q x) := by
  change (coefficientHom U f).totalMap q
      ((signedDiagram U F).oppositeEdgeComparison q (unionGradedCohomologyEquiv U F q x))=
    (signedDiagram U G).oppositeEdgeComparison q
      (unionGradedCohomologyEquiv U G q (SimplicialCochains.coefficientCohomology _ f q x))
  rw [FirstQuadrant.Hom.opposite_inclusion_natural,unionGradedCohomologyEquiv_coefficient]

end ANNS.Integral.CechSimplicial

namespace ANNS.Integral.SmallSingular
open ANNS.SmallSingular

universe u v w z
variable (X : Type u) [TopologicalSpace X] {κ : Type v} (U : κ → Set X)
    {F : Type w} {G : Type z} [AddCommGroup F] [AddCommGroup G] (f : F →ₗ[ℤ] G)
    (hconn : ∀ p (t : Fin (p+1) → κ),(⋂ i,U (t i)).Nonempty → PathConnectedSpace (⋂ i,U (t i)))

theorem constantGradedCohomologyEquiv_coefficient (q : ℕ)
    (x : CechComplexCoefficients.Cohomology U F q) :
    (CechSimplicial.coefficientHom (inSubset X ∘ U) f).edgeMap q
        (constantGradedCohomologyEquiv X U F hconn q x)=
      constantGradedCohomologyEquiv X U G hconn q (CechComplexCoefficients.coefficientCohomology U f q x) := by
  refine Quotient.inductionOn x ?_
  intro a
  apply congrArg ((CechSimplicial.signedDiagram (inSubset X ∘ U) G).edge.classOf
    (CechSimplicial.signedDiagram (inSubset X ∘ U) G).d_square q)
  apply Subtype.ext
  change (CechSimplicial.coefficientHom (inSubset X ∘ U) f).ambient
      (constantGradedEquiv X U F hconn q a.val).val=
    (constantGradedEquiv X U G hconn q (CechComplexCoefficients.coefficientMap U f q a.val)).val
  rw [constantGradedEquiv_apply,constantGradedEquiv_apply,FirstQuadrant.Hom.ambient_single]
  rfl

variable (hgood : ∀ p (t : Fin (p+1) → κ),(⋂ i,U (t i)).Nonempty → ContractibleSpace (⋂ i,U (t i)))

theorem goodCoverConstantTotalEquiv_coefficient (q : ℕ)
    (x : CechComplexCoefficients.Cohomology U F q) :
    (CechSimplicial.coefficientHom (inSubset X ∘ U) f).totalMap q
        (goodCoverConstantTotalEquiv X U F hgood q x)=
      goodCoverConstantTotalEquiv X U G hgood q (CechComplexCoefficients.coefficientCohomology U f q x) := by
  let hpath : ∀ p (t : Fin (p+1) → κ),(⋂ i,U (t i)).Nonempty → PathConnectedSpace (⋂ i,U (t i)) :=
    fun p t h ↦ by let := hgood p t h; infer_instance
  change (CechSimplicial.coefficientHom (inSubset X ∘ U) f).totalMap q
      ((CechSimplicial.signedDiagram (inSubset X ∘ U) F).edgeComparison q
        (constantGradedCohomologyEquiv X U F hpath q x))=
    (CechSimplicial.signedDiagram (inSubset X ∘ U) G).edgeComparison q
      (constantGradedCohomologyEquiv X U G hpath q (CechComplexCoefficients.coefficientCohomology U f q x))
  rw [FirstQuadrant.Hom.edge_inclusion_natural,constantGradedCohomologyEquiv_coefficient]

theorem goodCoverCechEquiv_coefficient (q : ℕ)
    (x : SimplicialCochains.Cohomology (cover X U : SSet) F q) :
    goodCoverCechEquiv X U G hgood q (SimplicialCochains.coefficientCohomology _ f q x)=
      CechComplexCoefficients.coefficientCohomology U f q (goodCoverCechEquiv X U F hgood q x) := by
  apply (goodCoverConstantTotalEquiv X U G hgood q).injective
  rw [goodCoverCechEquiv_via_total,← goodCoverConstantTotalEquiv_coefficient,
    goodCoverCechEquiv_via_total,CechSimplicial.unionTotalEquiv_coefficient]
  rfl

end ANNS.Integral.SmallSingular
