module

public import ANNSUedaBridge.TraceRealization

/-! # ANNS IV.6.9. The inverse-image stalk evaluated by ambient representatives. -/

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

open TopCat.Presheaf
open ANNS.ChapterII.OrderedCech.Comparison.Trace
variable {X : TopCat.{0}} {Z : Set X} {E : Z → Type} [∀ p, AddCommGroup (E p)]
    {F : AbSheaf X} {P : Coeff E}

namespace Realization
variable (D : Realization F P) {U V : Opens X} {W : Opens (TopCat.of Z)}

def atPoint (p : Z) : ↥(stalk F.obj p.val : AddCommGrpCat.{0}) →+ E p where
  toFun := D.value p
  map_zero' := by
    have he := D.value_germ p (show p.val ∈ (⊤ : Opens X) from trivial) 0
    rw [map_zero (D.trace _)] at he
    rw [show germ F.obj ⊤ p.val trivial 0 = 0 from (germ F.obj ⊤ p.val trivial).hom.map_zero] at he
    exact he
  map_add' := by
    intro a b
    obtain ⟨A,ha,x,rfl⟩ := exists_germ_eq F.obj a
    obtain ⟨B,hb,y,rfl⟩ := exists_germ_eq F.obj b
    let T := A ⊓ B
    have ht : p.val ∈ T := ⟨ha,hb⟩
    let x' := res F.obj (show T ≤ A from inf_le_left) x
    let y' := res F.obj (show T ≤ B from inf_le_right) y
    have hx : germ F.obj T p.val ht x' = germ F.obj A p.val ha x :=
      germ_res_apply F.obj (homOfLE inf_le_left) _ ht x
    have hy : germ F.obj T p.val ht y' = germ F.obj B p.val hb y :=
      germ_res_apply F.obj (homOfLE inf_le_right) _ ht y
    have e := D.value_germ p ht (x'+y')
    rw [map_add (D.trace T),show germ F.obj T p.val ht (x'+y') = _ from
      (germ F.obj T p.val ht).hom.map_add x' y'] at e
    rw [← hx,← hy,D.value_germ,D.value_germ]
    exact e

def decodeAt (p : Z) :
    ↥(stalk (Trace.inv Z F).obj p : AddCommGrpCat.{0}) →+ E p :=
  (D.atPoint p).comp (onStalk Z F p).inv.hom

theorem decodeAt_injective (p : Z) : Injective (D.decodeAt p) :=
  (D.value_injective p).comp
    ((ConcreteCategory.isIso_iff_bijective (onStalk Z F p).inv).mp inferInstance).1

def decode (a : S (Trace.inv Z F).obj W) (p : W) : E p.val :=
  D.decodeAt p.val (germ (Trace.inv Z F).obj W p.val p.property a)

theorem decode_onSec (a : S F.obj U) (p : tr Z U) :
    D.decode (W := tr Z U) (onSec Z F U a) p = (D.trace U a).val p := by
  change D.value p.val ((onStalk Z F p.val).inv
    (germ (Trace.inv Z F).obj (tr Z U) p.val p.property (onSec Z F U a))) = _
  rw [← onStalk_germ Z F p.val p.property,← ConcreteCategory.comp_apply,Iso.hom_inv_id]
  exact D.value_germ p.val p.property a

theorem decode_res {T : Opens (TopCat.of Z)} (h : T ≤ W)
    (a : S (Trace.inv Z F).obj W) (p : T) :
    D.decode (res (Trace.inv Z F).obj h a) p = D.decode a ⟨p.val,h p.property⟩ :=
  congrArg (D.decodeAt p.val)
    (germ_res_apply (Trace.inv Z F).obj (homOfLE h) _ p.property a)

end Realization

end
end ANNS.ChapterIV.GermCohomology
