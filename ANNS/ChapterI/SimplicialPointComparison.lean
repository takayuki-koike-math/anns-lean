module

public import ANNS.ChapterI.SimplicialUniversalCoefficients
public import ANNS.ChapterI.SmallSingularSubcomplex

/-! # Comparing actual homology maps through the singular point

The singular simplicial set of a point is terminal degree by degree.
If the two actual projections induce homology isomorphisms, any actual
map between their sources induces an isomorphism as well.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory
open scoped Simplicial

namespace ANNS.SimplicialPoint
open SimplicialCochains

universe u

abbrev point : SSet.{u} := SmallSingular.singular PUnit.{u+1}

instance pointObjSubsingleton (n : SimplexCategoryᵒᵖ) : Subsingleton (point.{u}.obj n) where
  allEq s t := by
    apply ULift.ext
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    exact Subsingleton.elim _ _

def projection (X : SSet.{u}) : X ⟶ point where
  app _ := TypeCat.ofHom (fun _ ↦ ULift.up (TopCat.ofHom (ContinuousMap.const _ PUnit.unit)))
  naturality _ _ _ := by apply ConcreteCategory.hom_ext; intro x; exact Subsingleton.elim _ _

theorem map_unique {X : SSet.{u}} (f g : X ⟶ point) : f=g := by
  ext n x
  exact Subsingleton.elim _ _

theorem comp_projection {X Y : SSet.{u}} (f : X ⟶ Y) : f ≫ projection Y=projection X :=
  map_unique _ _

theorem projection_homology_natural {X Y : SSet.{u}} (f : X ⟶ Y) (n : ℕ)
    (x : (integerComplex X).homology n) :
    (SSet.homologyMap (projection Y) (ModuleCat.of ℤ (ULift.{u} ℤ)) n).hom
      ((SSet.homologyMap f (ModuleCat.of ℤ (ULift.{u} ℤ)) n).hom x)=
        (SSet.homologyMap (projection X) (ModuleCat.of ℤ (ULift.{u} ℤ)) n).hom x := by
  have h := congrArg (fun k : (integerComplex X).homology n ⟶ (integerComplex point).homology n ↦ k.hom x)
    (SSet.homologyMap_comp (f := f) (g := projection Y) (R := ModuleCat.of ℤ (ULift.{u} ℤ)) X Y point n)
  rw [comp_projection] at h
  exact h.symm

theorem homologyMap_bijective_of_projections {X Y : SSet.{u}} (f : X ⟶ Y) (n : ℕ)
    (hX : Function.Bijective (SSet.homologyMap (projection X) (ModuleCat.of ℤ (ULift.{u} ℤ)) n).hom)
    (hY : Function.Bijective (SSet.homologyMap (projection Y) (ModuleCat.of ℤ (ULift.{u} ℤ)) n).hom) :
    Function.Bijective (SSet.homologyMap f (ModuleCat.of ℤ (ULift.{u} ℤ)) n).hom := by
  constructor
  · intro x y h
    apply hX.1
    rw [← projection_homology_natural f n x,← projection_homology_natural f n y,h]
  · intro y
    obtain ⟨x,hx⟩ := hX.2 ((SSet.homologyMap (projection Y) (ModuleCat.of ℤ (ULift.{u} ℤ)) n).hom y)
    refine ⟨x,hY.1 ?_⟩
    rw [projection_homology_natural,hx]

end ANNS.SimplicialPoint
