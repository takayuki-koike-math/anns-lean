module

public import ANNSUedaBridge.GermCoefficients

/-! # ANNS IV.6.13. A compatible action on local families makes a sheaf of modules. -/

@[expose] public section
open Set Function CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ANNS.ChapterII OrderedCech OrderedCech.Comparison
namespace ANNS.ChapterIV.GermCohomology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
attribute [local instance] has_ext

namespace Coeff
variable {Y : Type} [TopologicalSpace Y] {E : Y → Type} [∀ p,AddCommGroup (E p)]
    {P : Coeff E} {R : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}

structure LinearAction (R : TopCat.Sheaf RingCat.{0} (TopCat.of Y)) (P : Coeff E) where
  module : ∀ U : Opens Y,Module (R.obj.obj (op U)) (P.group U)
  linear : ∀ {U V : Opens Y} (i : V ⟶ U) (r : R.obj.obj (op U)) (s : P.group U),
    let _ := module U
    let _ := module V
    P.resHom i (r • s) = (R.obj.map i.op).hom r • P.resHom i s

namespace LinearAction
variable (A : LinearAction R P)

def obj (U : Opens Y) : ModuleCat (R.obj.obj (op U)) :=
  letI := A.module U
  ModuleCat.of (R.obj.obj (op U)) (P.group U)

def data : PresheafOfModules R.obj where
  obj U := A.obj U.unop
  map {U V} i := ModuleCat.ofHom (X := A.obj U.unop)
    (Y := (ModuleCat.restrictScalars (R.obj.map i).hom).obj (A.obj V.unop))
    { toFun := P.resHom i.unop
      map_add' := fun _ _ => rfl
      map_smul' := A.linear i.unop }
  map_id _ := by ext s; rfl
  map_comp _ _ := by ext s; rfl

def sheaf : SheafOfModules.{0} R where
  val := A.data
  isSheaf := P.sheaf.property

def iso : P.sheaf ≅ (SheafOfModules.toSheaf R).obj A.sheaf := Iso.refl _

end LinearAction
end Coeff

end
end ANNS.ChapterIV.GermCohomology
