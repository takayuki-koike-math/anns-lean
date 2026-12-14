module

public import ANNS.ChapterI.SingularSubdivisionSmall
public import ANNS.ChapterI.SmallSingularSubdivisionComparison

/-! # Every open cover computes actual ordinary singular cohomology

The actual small-chain inclusion induces an isomorphism on homology.
For complex coefficients, actual cochain restriction is a linear
equivalence. All subdivision data is constructed, not supplied.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory

namespace ANNS.SmallSingular

universe u v w
variable (X : Type u) [TopologicalSpace X] {κ : Type v} (U : κ → Set X)
    (hU : ∀ i,IsOpen (U i)) (hcover : ∀ x,∃ i,x ∈ U i)

include hU hcover in
theorem inclusion_homology_bijective (n : ℕ) :
    Function.Bijective (SSet.homologyMap (cover X U).ι (ModuleCat.of ℤ (ULift.{u} ℤ)) n).hom :=
  SubcomplexSubdivision.inclusion_homology_bijective (cover X U)
    (SingularSubdivision.data X U hU hcover) n

variable (F : Type w) [AddCommGroup F] [Module ℂ F]

include hU hcover in
theorem ordinaryRestriction_bijective_of_openCover (n : ℕ) :
    Function.Bijective (ordinaryRestriction X U F n) :=
  ordinaryRestriction_bijective X U F (SingularSubdivision.data X U hU hcover) n

def ordinaryOpenCoverEquiv (n : ℕ) : AlgebraicTopology.SingularCohomology X F n ≃ₗ[ℂ]
    SimplicialCochains.Cohomology (cover X U : SSet) F n :=
  ordinaryRestrictionEquiv X U F (SingularSubdivision.data X U hU hcover) n

theorem ordinaryOpenCoverEquiv_apply (n : ℕ) (x : AlgebraicTopology.SingularCohomology X F n) :
    ordinaryOpenCoverEquiv X U hU hcover F n x=ordinaryRestriction X U F n x := rfl

def goodOpenCoverOrdinaryCechEquiv
    (hgood : ∀ q (t : Fin (q+1) → κ),(⋂ i,U (t i)).Nonempty → ContractibleSpace (⋂ i,U (t i)))
    (n : ℕ) : AlgebraicTopology.SingularCohomology X F n ≃ₗ[ℂ]
      CechComplexCoefficients.Cohomology U F n :=
  (ordinaryOpenCoverEquiv X U hU hcover F n).trans (goodCoverCechEquiv X U F hgood n)

theorem goodOpenCoverOrdinaryCechEquiv_via_small
    (hgood : ∀ q (t : Fin (q+1) → κ),(⋂ i,U (t i)).Nonempty → ContractibleSpace (⋂ i,U (t i)))
    (n : ℕ) (x : AlgebraicTopology.SingularCohomology X F n) :
    goodOpenCoverOrdinaryCechEquiv X U hU hcover F hgood n x=
      goodCoverCechEquiv X U F hgood n (ordinaryRestriction X U F n x) := rfl

end ANNS.SmallSingular
