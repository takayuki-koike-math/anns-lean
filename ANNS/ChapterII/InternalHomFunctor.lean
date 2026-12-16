module

public import ANNS.ChapterII.InternalHomSheaf

/-! # ANNS II.3.103, II.3.108. Global sections, composition and postcomposition. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.InternalHom

open Modules Descent Descent.Frame
universe u
variable {X : RingedSpace.{u}} {U V W T D : Opens X}
    {M N P Q : Modules.Mod X}

def ofHom (a : M ⟶ N) (U : Opens X) : sections M N U :=
  ⟨fun j ↦ (a.val.app (op j.val)).hom,
    fun _ j s ↦ (PresheafOfModules.naturality_apply a.val (homOfLE j).op s).symm⟩

def toHom (f : sections M N ⊤) : M ⟶ N where
  val := {
    app V := ModuleCat.ofHom (atOpen f (le_top : V.unop ≤ ⊤))
    naturality := by
      intro V W i
      ext s
      exact (natural f le_top i.unop.le s).symm }

def globals (M N : Modules.Mod X) : (M ⟶ N) ≃ sec (homSheaf M N) ⊤ where
  toFun a := ofHom a ⊤
  invFun := toHom
  left_inv _ := by ext; rfl
  right_inv _ := rfl

def compose (f : sections M N U) (g : sections N P U) : sections M P U := by
  refine ⟨fun i ↦ (atOpen g i.property).comp (atOpen f i.property),?_⟩
  intro V T h k s
  simp only [LinearMap.comp_apply,natural]

theorem compose_apply (f : sections M N U) (g : sections N P U) (h : T ≤ U) (x : sec M T) :
    atOpen (compose f g) h x = atOpen g h (atOpen f h x) := rfl

def postMap (M : Modules.Mod X) (a : N ⟶ P) (U : Opens X) :
    sections M N U →ₗ[R X U] sections M P U where
  toFun f := compose f (ofHom a U)
  map_add' f g := ext fun i s ↦ map_add (a.val.app _).hom (atOpen f i s) (atOpen g i s)
  map_smul' r f := ext fun i s ↦ map_smul (a.val.app _).hom (resR i r) (atOpen f i s)

local instance sectionModule (M N : Modules.Mod X) (T : (Opens X)ᵒᵖ) :
    Module ((ring X).obj.obj T) ((groups M N).obj T) :=
  inferInstanceAs (Module (R X T.unop) (sections M N T.unop))

def post (M : Modules.Mod X) (a : N ⟶ P) : homSheaf M N ⟶ homSheaf M P where
  val := {
    app U := ModuleCat.ofHom (postMap M a U.unop)
    naturality := fun _ ↦ rfl }

theorem globals_post (a : N ⟶ P) (b : M ⟶ N) :
    globals M P (b ≫ a) = (post M a).val.app (op ⊤) (globals M N b) := rfl

def functor (M : Modules.Mod X) : Modules.Mod X ⥤ Modules.Mod X where
  obj N := homSheaf M N
  map a := post M a
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

instance additive (M : Modules.Mod X) : (functor M).Additive where
  map_add := by
    intro N P a b
    ext1
    ext U s
    rfl

end ANNS.ChapterII.Ringed.InternalHom
