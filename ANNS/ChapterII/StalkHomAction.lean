module

public import ANNS.ChapterII.StalkHomRepresentatives

/-! # ANNS II.3.103–104. A canonical linear map from the stalk of internal Hom, before imposing any finiteness. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.StalkHom

open Modules Descent Descent.Frame
universe u
variable {X : RingedSpace.{u}} {U V W T D : Opens X}
    {M N P Q : Modules.Mod X}
 {x : X}
open Twist.LocalCoordinates TensorStalk
open InternalHom (homSheaf dual scalars sections atOpen eval)
attribute [local instance] InternalHom.sectionModule

theorem add_left (a b : stalk (homSheaf M N) x) (c : stalk M x) :
    value (a+b) c = value a c + value b c := by
  obtain ⟨U,hu,s,t,v,rfl,rfl,rfl⟩ := three a b c
  rw [← map_add,value_germ,value_germ,value_germ,← map_add]
  rfl

theorem add_right (a : stalk (homSheaf M N) x) (b c : stalk M x) :
    value a (b+c) = value a b + value a c := by
  obtain ⟨U,hu,s,t,v,rfl,rfl,rfl⟩ := three a b c
  rw [← map_add,value_germ,value_germ,value_germ,← map_add]
  exact congrArg (germ N hu) (map_add (atOpen s le_rfl) t v)

theorem smul_left (r : X.presheaf.stalk x) (a : stalk (homSheaf M N) x) (b : stalk M x) :
    value (r • a) b = r • value a b := by
  obtain ⟨U,hu,l,s,t,rfl,rfl,rfl⟩ := scalar r a b
  rw [← germ_smul,value_germ,value_germ,← germ_smul]
  change germ N hu (resR (le_refl U) l • applyAt s t) = _
  rw [Atlas.idR]

theorem smul_right (r : X.presheaf.stalk x) (a : stalk (homSheaf M N) x) (b : stalk M x) :
    value a (r • b) = r • value a b := by
  obtain ⟨U,hu,l,s,t,rfl,rfl,rfl⟩ := scalar r a b
  rw [← germ_smul,value_germ,value_germ,← germ_smul]
  exact congrArg (germ N hu) (map_smul (atOpen s le_rfl) l t)

def action (M N : Modules.Mod X) (x : X) :
    stalk (homSheaf M N) x →ₗ[X.presheaf.stalk x]
      stalk M x →ₗ[X.presheaf.stalk x] stalk N x where
  toFun a := {
    toFun := value a
    map_add' := add_right a
    map_smul' := fun r b ↦ smul_right r a b }
  map_add' f g := LinearMap.ext (add_left f g)
  map_smul' r f := LinearMap.ext (smul_left r f)

theorem action_germ (hu : x ∈ U) (f : sec (homSheaf M N) U) (a : sec M U) :
    action M N x (germ _ hu f) (germ M hu a) = germ N hu (atOpen f le_rfl a) :=
  value_germ hu f a

theorem action_global (f : M ⟶ N) (hu : x ∈ U) :
    action M N x (germ _ hu (InternalHom.ofHom f U)) = pointMap x f := by
  ext v
  obtain ⟨T,k,ht,a,rfl⟩ := rep hu v
  rw [← germ_res k _ ht,action_germ,pointMap_germ]
  rfl

end ANNS.ChapterII.Ringed.StalkHom
