module

public import ANNS.ChapterII.TensorStalkRepresentatives
public import ANNS.ChapterII.TensorStalkLocal

/-! # ANNS after II.3.104, Stacks 01CB. The inverse comparison from the tensor product over the stalk ring. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.TensorStalk

open Modules Descent Descent.Frame RankDescent Twist.LocalCoordinates
open MonoidalCategory
open scoped TensorProduct
universe u
variable {X : RingedSpace.{u}} {U V W T D : Opens X} {M N P Q : Modules.Mod X} {x : X}

theorem add_left (a b : stalk M x) (c : stalk N x) :
    couple (a+b) c = couple a c + couple b c := by
  obtain ⟨U,hu,s,t,v,rfl,rfl,rfl⟩ := three a b c
  rw [← map_add,couple_germ,couple_germ,couple_germ,pureTensor,TensorProduct.add_tmul,
    map_add,map_add]
  rfl

theorem add_right (a : stalk M x) (b c : stalk N x) :
    couple a (b+c) = couple a b + couple a c := by
  obtain ⟨U,hu,s,t,v,rfl,rfl,rfl⟩ := three a b c
  rw [← map_add,couple_germ,couple_germ,couple_germ,pureTensor,TensorProduct.tmul_add,
    map_add,map_add]
  rfl

theorem smul_left (r : X.presheaf.stalk x) (a : stalk M x) (b : stalk N x) :
    couple (r • a) b = r • couple a b := by
  obtain ⟨U,hu,l,s,t,rfl,rfl,rfl⟩ := scalar r a b
  rw [← germ_smul,couple_germ,couple_germ,pureTensor,← TensorProduct.smul_tmul',
    map_smul,germ_smul]
  rfl

theorem smul_right (r : X.presheaf.stalk x) (a : stalk M x) (b : stalk N x) :
    couple a (r • b) = r • couple a b := by
  obtain ⟨U,hu,l,s,t,rfl,rfl,rfl⟩ := scalar r a b
  rw [← germ_smul,couple_germ,couple_germ,pureTensor,TensorProduct.tmul_smul,
    map_smul,germ_smul]
  rfl

def bilinear (M N : Modules.Mod X) (x : X) :
    stalk M x →ₗ[X.presheaf.stalk x] stalk N x →ₗ[X.presheaf.stalk x]
      stalk ((Modules.tensor N).obj M) x where
  toFun a := {
    toFun := couple a
    map_add' := add_right a
    map_smul' := fun r b ↦ smul_right r a b }
  map_add' a b := LinearMap.ext (add_left a b)
  map_smul' r a := LinearMap.ext (smul_left r a)

def fromTensor (M N : Modules.Mod X) (x : X) :
    target M N x →ₗ[X.presheaf.stalk x] stalk ((Modules.tensor N).obj M) x :=
  TensorProduct.lift (bilinear M N x)

theorem fromTensor_pure (hu : x ∈ U) (a : sec M U) (b : sec N U) :
    fromTensor M N x (germ M hu a ⊗ₜ[X.presheaf.stalk x] germ N hu b) =
      germ ((Modules.tensor N).obj M) hu (pureTensor a b) := couple_germ hu a b

end ANNS.ChapterII.Ringed.TensorStalk
