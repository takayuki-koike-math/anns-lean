module

public import ANNS.ChapterII.RingedFlat
public import Mathlib.Algebra.Category.ModuleCat.Stalk

/-! # II.3.107. The filtered colimits underlying inverse image of modules -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

namespace ANNS.ChapterII.Ringed


namespace Modules
open SheafOfModules
universe u

variable {X : RingedSpace.{u}}
variable {Y : RingedSpace.{u}} (f : X ⟶ Y)

namespace Inverse
variable (M : Mod Y) {T D : (Opens X)ᵒᵖ} {V W : (Opens Y)ᵒᵖ}

abbrev L := (Opens.map f.hom.base).op
abbrev neighborhoods (T : (Opens X)ᵒᵖ) := CostructuredArrow (L f) T
abbrev proj (T : (Opens X)ᵒᵖ) := CostructuredArrow.proj (L f) T
abbrev rawR := (L f).lan.obj Y.presheaf ⋙ forget₂ CommRingCat RingCat.{u}
abbrev rawA := (L f).lan.obj M.val.presheaf

abbrev rings (T : (Opens X)ᵒᵖ) := proj f T ⋙ (ring Y).obj
abbrev groups (T : (Opens X)ᵒᵖ) := proj f T ⋙ M.val.presheaf

abbrev coneR (T : (Opens X)ᵒᵖ) :=
  isColimitOfPreserves (forget₂ CommRingCat RingCat.{u})
    ((L f).isPointwiseLeftKanExtensionLeftKanExtensionUnit Y.presheaf T)

abbrev coneA (T : (Opens X)ᵒᵖ) :=
  (L f).isPointwiseLeftKanExtensionLeftKanExtensionUnit M.val.presheaf T

def rIn (i : neighborhoods f T) : (ring Y).obj.obj i.left ⟶ (rawR f).obj T :=
  (forget₂ CommRingCat RingCat.{u}).map
    (((L f).lanUnit.app Y.presheaf).app i.left ≫ ((L f).lan.obj Y.presheaf).map i.hom)

def mIn (i : neighborhoods f T) : M.val.presheaf.obj i.left ⟶ (rawA f M).obj T :=
  ((L f).lanUnit.app M.val.presheaf).app i.left ≫ (rawA f M).map i.hom

abbrev scalars (T : (Opens X)ᵒᵖ) : Module ((rawR f).obj T) ((rawA f M).obj T) :=
  letI (i : neighborhoods f T) : Module ((rings f T).obj i) ((groups f M T).obj i) :=
    inferInstanceAs (Module ((ring Y).obj.obj i.left) (M.val.presheaf.obj i.left))
  IsColimit.module (rings f T) (groups f M T) (fun _ _ _ ↦ M.val.map_smul _ _ _)
    (coneR f T) (coneA f M T)

attribute [local instance] scalars

theorem in_smul (i : neighborhoods f T) (r : (ring Y).obj.obj i.left)
    (m : M.val.presheaf.obj i.left) :
    mIn f M i (r • m) = rIn f i r • mIn f M i m :=
  letI (i : neighborhoods f T) : Module ((rings f T).obj i) ((groups f M T).obj i) :=
    inferInstanceAs (Module ((ring Y).obj.obj i.left) (M.val.presheaf.obj i.left))
  IsColimit.ι_smul (rings f T) (groups f M T) (fun _ _ _ ↦ M.val.map_smul _ _ _)
    (coneR f T) (coneA f M T) i r m

theorem reps (r : (rawR f).obj T) (m : (rawA f M).obj T) :
    ∃ (i : neighborhoods f T) (a : (ring Y).obj.obj i.left) (b : M.val.presheaf.obj i.left),
      rIn f i a = r ∧ mIn f M i b = m := by
  obtain ⟨i,a,rfl⟩ := Concrete.isColimit_exists_rep (rings f T) (coneR f T) r
  obtain ⟨j,b,rfl⟩ := Concrete.isColimit_exists_rep (groups f M T) (coneA f M T) m
  let k := IsFiltered.max i j
  let α := IsFiltered.leftToMax i j
  let β := IsFiltered.rightToMax i j
  let cR := (forget₂ CommRingCat RingCat.{u}).mapCocone
    ((Functor.LeftExtension.mk _ ((L f).leftKanExtensionUnit Y.presheaf)).coconeAt T)
  let cM := (Functor.LeftExtension.mk _ ((L f).leftKanExtensionUnit M.val.presheaf)).coconeAt T
  exact ⟨k,(rings f T).map α a,(groups f M T).map β b,
    ConcreteCategory.congr_hom (cR.w α) a,
    ConcreteCategory.congr_hom (cM.w β) b⟩

end Inverse
end Modules
end ANNS.ChapterII.Ringed
