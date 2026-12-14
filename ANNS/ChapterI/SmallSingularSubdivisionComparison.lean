module

public import ANNS.ChapterI.SubcomplexSubdivision
public import ANNS.ChapterI.SimplicialUniversalCoefficients
public import ANNS.ChapterI.SmallSingularCechComparison

/-! # The ordinary singular comparison from actual subdivision data

The map is restriction of cochains along the actual inclusion of the
small singular subcomplex. All algebraic and coefficient steps are proved.
The supplied data is an actual chain endomorphism, chain homotopy, support
control, and eventual smallness. Its geometric construction for an
arbitrary open cover is proved in `SingularSubdivisionSmall` and used by
the public no-subdivision-input results in `SmallSingularOpenCover`.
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
    (F : Type w) [AddCommGroup F] [Module ℂ F]

def ordinaryRestriction (n : ℕ) : AlgebraicTopology.SingularCohomology X F n →ₗ[ℂ]
    SimplicialCochains.Cohomology (cover X U : SSet) F n :=
  (SimplicialCochains.cohomologyPullback F (cover X U).ι n).comp
    (AlgebraicTopology.singularFunctionCohomologyEquiv X F n).symm.toLinearMap

variable (D : SubcomplexSubdivision.Data (cover X U))

include D in
theorem ordinaryRestriction_bijective (n : ℕ) : Function.Bijective (ordinaryRestriction X U F n) :=
  (SimplicialCochains.cohomologyPullback_bijective_of_homology F (cover X U).ι n
    (SubcomplexSubdivision.inclusion_homology_bijective (cover X U) D n)).comp
      (AlgebraicTopology.singularFunctionCohomologyEquiv X F n).symm.bijective

def ordinaryRestrictionEquiv (n : ℕ) : AlgebraicTopology.SingularCohomology X F n ≃ₗ[ℂ]
    SimplicialCochains.Cohomology (cover X U : SSet) F n :=
  LinearEquiv.ofBijective (ordinaryRestriction X U F n) (ordinaryRestriction_bijective X U F D n)

theorem ordinaryRestrictionEquiv_apply (n : ℕ) (x : AlgebraicTopology.SingularCohomology X F n) :
    ordinaryRestrictionEquiv X U F D n x=ordinaryRestriction X U F n x := rfl

def ordinaryCechEquiv
    (hU : ∀ q (t : Fin (q+1) → κ),(⋂ i,U (t i)).Nonempty → ContractibleSpace (⋂ i,U (t i)))
    (n : ℕ) : AlgebraicTopology.SingularCohomology X F n ≃ₗ[ℂ]
      CechComplexCoefficients.Cohomology U F n :=
  (ordinaryRestrictionEquiv X U F D n).trans (goodCoverCechEquiv X U F hU n)

theorem ordinaryCechEquiv_via_small
    (hU : ∀ q (t : Fin (q+1) → κ),(⋂ i,U (t i)).Nonempty → ContractibleSpace (⋂ i,U (t i)))
    (n : ℕ) (x : AlgebraicTopology.SingularCohomology X F n) :
    ordinaryCechEquiv X U F D hU n x=
      goodCoverCechEquiv X U F hU n (ordinaryRestriction X U F n x) := rfl

end ANNS.SmallSingular
