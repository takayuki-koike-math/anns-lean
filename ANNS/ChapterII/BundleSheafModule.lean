module

public import ANNS.ChapterII.BundleSheafPredicate

/-! # ANNS II.3.108. Module structure and evaluation at individual points. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.BundleSections

open Descent.Frame InternalHom
variable {S : TopCat.{0}} {B : Functions S} {U T D : Opens S}
    {V : S → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]

namespace Regular
variable (P : Regular B V)

def restrict (h : T ≤ U) : P.sections U →+ P.sections T where
  toFun s := ⟨fun x ↦ s.val ⟨x.val,h x.property⟩,
    P.represents.sheafify.res (homOfLE h) s.val s.property⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def groups : S.Presheaf AddCommGrpCat.{0} where
  obj U := AddCommGrpCat.of (P.sections U.unop)
  map i := AddCommGrpCat.ofHom (P.restrict i.unop.le)
  map_id _ := rfl
  map_comp _ _ := rfl

theorem isSheaf : P.groups.IsSheaf :=
  (TopCat.Presheaf.isSheaf_iff_isSheaf_comp' (forget AddCommGrpCat.{0}) P.groups).mpr
    (TopCat.subpresheafToTypes.isSheaf P.represents.sheafify)

def sheaf : Modules.Mod (space B) := by
  letI (T : (Opens S)ᵒᵖ) : Module ((Modules.ring (space B)).obj.obj T) (P.groups.obj T) :=
    inferInstanceAs (Module (B.ring T.unop) (P.sections T.unop))
  exact ⟨PresheafOfModules.ofPresheaf P.groups (fun {_ _} _ _ _ ↦ rfl), P.isSheaf⟩

abbrev ev (s : sec P.sheaf U) (x : U) : V x.val := (show P.sections U from s).val x

theorem ext {s t : sec P.sheaf U} (h : ∀ x : U, P.ev s x = P.ev t x) : s = t :=
  Subtype.ext (funext h)

theorem ev_smul (a : B.ring U) (s : sec P.sheaf U) (x : U) :
    P.ev (a • s) x = a.val x • P.ev s x := rfl

theorem res (h : T ≤ U) (s : sec P.sheaf U) (x : T) :
    P.ev (resM h s) x = P.ev s ⟨x.val,h x.property⟩ := rfl

def evalAdd (x : U) : sec P.sheaf U →+ V x.val where
  toFun s := P.ev s x
  map_zero' := rfl
  map_add' _ _ := rfl

theorem ev_sum {I : Type} [Fintype I] (s : I → sec P.sheaf U) (x : U) :
    P.ev (∑ i, s i) x = ∑ i, P.ev (s i) x := map_sum (P.evalAdd x) _ _

end Regular

end ANNS.ChapterII.Ringed.BundleSections
