module

public import ANNS.ChapterI.SmoothSingularConvexHomology
public import ANNS.ChapterI.SingularPointProjection
public import Mathlib.Analysis.Convex.Contractible

/-! # The actual smooth/ordinary inclusion is a local homology isomorphism

For a nonempty convex subset, both actual projections to a point are
isomorphisms. Their naturality proves the result for the actual inclusion.
Universal coefficients then give the actual cochain restriction theorem.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory
open scoped Simplicial

namespace ANNS.SmoothSingular
open SimplicialCochains SimplicialPoint

universe u v
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set E) (hU : Convex ℝ U) (hne : U.Nonempty)

include hU hne in
theorem convex_ordinary_homology_bijective (n : ℕ) :
    Function.Bijective (SSet.homologyMap (ordinarySubsetMap (E := E) U)
      (ModuleCat.of ℤ (ULift.{u} ℤ)) n).hom := by
  let : ContractibleSpace U := hU.contractibleSpace hne
  obtain ⟨a,ha⟩ := hne
  exact homologyMap_bijective_of_projections (ordinarySubsetMap (E := E) U) n
    (convex_projection_bijective hU a ha n) (subset_projection_bijective E U n)

include hU hne in
theorem convex_ordinary_restriction_bijective (F : Type v) [AddCommGroup F] [Module ℂ F] (n : ℕ) :
    Function.Bijective (cohomologyPullback F (ordinarySubsetMap (E := E) U) n) :=
  cohomologyPullback_bijective_of_homology F _ n (convex_ordinary_homology_bijective U hU hne n)

def convexOrdinaryCohomologyEquiv (F : Type v) [AddCommGroup F] [Module ℂ F] (n : ℕ) :
    Cohomology (SmallSingular.inSubset E U : SSet) F n ≃ₗ[ℂ]
      Cohomology (subsetSimplicial E E U) F n :=
  LinearEquiv.ofBijective (cohomologyPullback F (ordinarySubsetMap (E := E) U) n)
    (convex_ordinary_restriction_bijective U hU hne F n)

end ANNS.SmoothSingular
