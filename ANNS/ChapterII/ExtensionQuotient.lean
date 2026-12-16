module

public import ANNS.ChapterII.ExtensionRepresent

/-! # ANNS II.3.47, II.3.108. Classification up to isomorphism over the two end objects. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits

namespace ANNS.ChapterII.YonedaExtension

open CategoryTheory.Abelian
universe u v w
variable {C : Type u} [Category.{v} C] [Abelian C]
    {S T R : ShortComplex C} {A B D : C} (h : S.ShortExact) (k : T.ShortExact)

namespace Row
variable (E D T : Row A B)

protected theorem refl : E.Equivalent E :=
  ⟨Iso.refl _,Category.comp_id _,Category.id_comp _⟩

protected theorem symm (h : E.Equivalent D) : D.Equivalent E := by
  obtain ⟨b,h₁,h₂⟩ := h
  exact ⟨b.symm,by rw [Iso.symm_hom,← h₁,Category.assoc,Iso.hom_inv_id,Category.comp_id],
    by rw [Iso.symm_hom,← h₂,Iso.inv_hom_id_assoc]⟩

protected theorem trans (h : E.Equivalent D) (k : D.Equivalent T) : E.Equivalent T := by
  obtain ⟨a,h₁,h₂⟩ := h
  obtain ⟨b,k₁,k₂⟩ := k
  exact ⟨a ≪≫ b,by rw [Iso.trans_hom,← Category.assoc,h₁,k₁],
    by rw [Iso.trans_hom,Category.assoc,k₂,h₂]⟩

def setoid (A B : C) : Setoid (Row A B) :=
  ⟨Equivalent, Row.refl,fun h ↦ Row.symm _ _ h,fun h k ↦ Row.trans _ _ _ h k⟩

abbrev Classes (A B : C) := Quotient (setoid A B)

def ofRow : Classes A B := Quotient.mk _ E

theorem ofRow_eq : E.ofRow = D.ofRow ↔ E.Equivalent D :=
  ⟨fun h ↦ Quotient.exact h,fun h ↦ Quotient.sound (s := setoid A B) h⟩

variable [HasExt.{w} C] [EnoughInjectives C]

def classification (A B : C) : Classes A B ≃ Ext.{w} A B 1 := by
  let f : Classes A B → Ext.{w} A B 1 :=
    Quotient.lift (s := setoid A B) (fun E : Row A B ↦ (E.cls : Ext.{w} A B 1)) (fun e d h ↦ (equal_iff e d).mpr h)
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    exact fun a b h ↦ (ofRow_eq a b).mpr ((equal_iff a b).mp h)
  · intro x
    obtain ⟨a,h⟩ := exists_row x
    exact ⟨a.ofRow,h⟩

theorem classification_apply : classification A B E.ofRow = E.cls := rfl

end Row

end ANNS.ChapterII.YonedaExtension
