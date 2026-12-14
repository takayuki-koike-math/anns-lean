module

public import ANNS.ChapterI.SimplicialPointComparison
public import ANNS.ChapterI.SmallSingularSubsetIso

/-! # The actual projection of a contractible singular complex to a point

The map is identified with the projection in mathlib's proved homotopy
equivalence, rather than replacing it by an arbitrary isomorphism.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory ContinuousMap
open scoped Simplicial

namespace ANNS.SimplicialPoint
open SimplicialCochains SmallSingular

universe u
variable (X : Type u) [TopologicalSpace X]

theorem contractible_projection_bijective [ContractibleSpace X] (n : ℕ) :
    Function.Bijective (SSet.homologyMap (projection (singular X))
      (ModuleCat.of ℤ (ULift.{u} ℤ)) n).hom := by
  let e : X ≃ₕ PUnit.{u+1} := (ContractibleSpace.hequiv X PUnit.{u+1}).some
  have he : TopCat.toSSet.map (TopCat.ofHom e.toFun)=projection (singular X) := map_unique _ _
  rw [← he]
  exact (AlgebraicTopology.singularHomologyIsoOfHomotopyEquiv e (ModuleCat.of ℤ (ULift.{u} ℤ)) n).toLinearEquiv.bijective

theorem subset_projection_bijective (U : Set X) [ContractibleSpace U] (n : ℕ) :
    Function.Bijective (SSet.homologyMap (projection (inSubset X U : SSet))
      (ModuleCat.of ℤ (ULift.{u} ℤ)) n).hom := by
  let e := (SSet.homologyFunctor (ModuleCat.of ℤ (ULift.{u} ℤ)) n).mapIso (subsetIso X U).symm
  have h := (contractible_projection_bijective U n).comp e.toLinearEquiv.bijective
  change Function.Bijective (fun x ↦
    (SSet.homologyMap (projection (singular U)) (ModuleCat.of ℤ (ULift.{u} ℤ)) n).hom
      ((SSet.homologyMap (subsetIso X U).inv (ModuleCat.of ℤ (ULift.{u} ℤ)) n).hom x)) at h
  simpa only [projection_homology_natural] using h

end ANNS.SimplicialPoint
