module

public import ANNS.ChapterI.IntegralCechCoefficientNaturality
public import ANNS.ChapterI.IntegralOrdinaryCoefficientMaps
public import ANNS.ChapterI.IntegralTriangulatedCech

/-! # I.7.24: the ordinary singular/Cech isomorphism is natural in the abelian coefficient group -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory

namespace ANNS.Integral.SmallSingular
open ANNS.SmallSingular ANNS.Integral.SimplicialCochains

universe u v w z
variable (X : Type u) [TopologicalSpace X] {κ : Type v} (U : κ → Set X)
    {F : Type w} {G : Type z} [AddCommGroup F] [AddCommGroup G] (f : F →ₗ[ℤ] G)

theorem ordinaryRestriction_coefficient (q : ℕ) (x : ANNS.AlgebraicTopology.SingularCohomology X F q) :
    ordinaryRestriction X U G q (ordinaryCoefficientMap (singular X) f q x)=
      coefficientCohomology (cover X U : SSet) f q (ordinaryRestriction X U F q x) := by
  change cohomologyPullback G (cover X U).ι q
      ((ordinaryCohomologyEquiv (singular X) G q).symm (ordinaryCoefficientMap (singular X) f q x))=_
  rw [ordinaryCohomologyEquiv_symm_coefficient]
  exact (coefficientCohomology_pullback (singular X) f (cover X U).ι q _).symm

variable (hU : ∀ i,IsOpen (U i)) (hcover : ∀ x,∃ i,x ∈ U i)
    (hgood : ∀ p (t : Fin (p+1) → κ),(⋂ i,U (t i)).Nonempty → ContractibleSpace (⋂ i,U (t i)))

theorem goodOpenCoverOrdinaryCechEquiv_coefficient (q : ℕ)
    (x : ANNS.AlgebraicTopology.SingularCohomology X F q) :
    goodOpenCoverOrdinaryCechEquiv X U hU hcover G hgood q (ordinaryCoefficientMap (singular X) f q x)=
      CechComplexCoefficients.coefficientCohomology U f q
        (goodOpenCoverOrdinaryCechEquiv X U hU hcover F hgood q x) := by
  rw [goodOpenCoverOrdinaryCechEquiv_via_small,ordinaryRestriction_coefficient,
    goodCoverCechEquiv_coefficient,goodOpenCoverOrdinaryCechEquiv_via_small]

end ANNS.Integral.SmallSingular
