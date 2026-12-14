module

public import ANNS.ChapterI.IntegralSmallSingularCechComparison
public import ANNS.ChapterI.SmallSingularOpenCover
public import ANNS.ChapterI.SimplicialArbitraryCoefficients

/-! # I.7.24: the actual good-cover comparison with arbitrary abelian coefficients

The original unrestricted Cech complex, including repetitions and all
orders of indices, computes the actual ordinary singular cohomology.
The passage through small simplices is the literal cochain restriction.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory

namespace ANNS.Integral.SmallSingular
open ANNS.SmallSingular ANNS.Integral.SimplicialCochains

universe u v w
variable (X : Type u) [TopologicalSpace X] {κ : Type v} (U : κ → Set X)
    (hU : ∀ i,IsOpen (U i)) (hcover : ∀ x,∃ i,x ∈ U i)
    (F : Type w) [AddCommGroup F]

def ordinaryRestriction (q : ℕ) : ANNS.AlgebraicTopology.SingularCohomology X F q →ₗ[ℤ]
    Cohomology (cover X U : SSet) F q :=
  cohomologyPullback F (cover X U).ι q ∘ₗ (ordinaryCohomologyEquiv (singular X) F q).symm.toLinearMap

include hU hcover in
theorem ordinaryRestriction_bijective (q : ℕ) : Function.Bijective (ordinaryRestriction X U F q) :=
  (cohomologyPullback_bijective_arbitrary F (cover X U).ι
    (inclusion_homology_bijective X U hU hcover) q).comp
      (ordinaryCohomologyEquiv (singular X) F q).symm.bijective

def ordinaryOpenCoverEquiv (q : ℕ) : ANNS.AlgebraicTopology.SingularCohomology X F q ≃ₗ[ℤ]
    Cohomology (cover X U : SSet) F q :=
  LinearEquiv.ofBijective (ordinaryRestriction X U F q)
    (ordinaryRestriction_bijective X U hU hcover F q)

theorem ordinaryOpenCoverEquiv_apply (q : ℕ) (x : ANNS.AlgebraicTopology.SingularCohomology X F q) :
    ordinaryOpenCoverEquiv X U hU hcover F q x=ordinaryRestriction X U F q x := rfl

def goodOpenCoverOrdinaryCechEquiv
    (hgood : ∀ p (t : Fin (p+1) → κ),(⋂ i,U (t i)).Nonempty → ContractibleSpace (⋂ i,U (t i)))
    (q : ℕ) : ANNS.AlgebraicTopology.SingularCohomology X F q ≃ₗ[ℤ]
      CechComplexCoefficients.Cohomology U F q :=
  (ordinaryOpenCoverEquiv X U hU hcover F q).trans (goodCoverCechEquiv X U F hgood q)

theorem goodOpenCoverOrdinaryCechEquiv_via_small
    (hgood : ∀ p (t : Fin (p+1) → κ),(⋂ i,U (t i)).Nonempty → ContractibleSpace (⋂ i,U (t i)))
    (q : ℕ) (x : ANNS.AlgebraicTopology.SingularCohomology X F q) :
    goodOpenCoverOrdinaryCechEquiv X U hU hcover F hgood q x=
      goodCoverCechEquiv X U F hgood q (ordinaryRestriction X U F q x) := rfl

end ANNS.Integral.SmallSingular
