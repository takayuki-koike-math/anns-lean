module

public import ANNS.ChapterII.ExtensionFactor

/-! # ANNS II.3.47, II.3.108. The Yoneda class of a pullback, and the obstruction to changing a lift. -/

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
variable [HasExt.{w} C]

theorem class_seq (g : A ⟶ S.X₃) :
    (exact h g).extClass = (Ext.mk₀ g).comp h.extClass (zero_add 1) :=
  (Ext.comp_mk₀_id (exact h g).extClass).symm.trans
    (ShortComplex.ShortExact.extClass_naturality (exact h g) h (toSeq g))

def boundary (A : C) : (A ⟶ S.X₃) →+ Ext.{w} A S.X₁ 1 :=
  (Ext.postcomp h.extClass A (zero_add 1)).comp Ext.addEquiv₀.symm.toAddMonoidHom

theorem boundary_apply (p : A ⟶ S.X₃) :
    boundary h A p = (Ext.mk₀ p).comp h.extClass (zero_add 1) := rfl

theorem boundary_zero (p : A ⟶ S.X₃) :
    boundary h A p = 0 ↔ ∃ t : A ⟶ S.X₂, t ≫ S.g = p := by
  constructor
  · intro hp
    obtain ⟨z,hz⟩ := Ext.covariant_sequence_exact₃ A h (Ext.mk₀ p) rfl hp
    obtain ⟨b,rfl⟩ := (Ext.mk₀_bijective A S.X₂).2 z
    rw [Ext.mk₀_comp_mk₀] at hz
    exact ⟨b,(Ext.mk₀_bijective _ _).1 hz⟩
  · rintro ⟨t,rfl⟩
    rw [boundary_apply,← Ext.mk₀_comp_mk₀,Ext.comp_assoc_of_second_deg_zero,
      h.comp_extClass,Ext.comp_zero]

theorem boundary_eq (p q : A ⟶ S.X₃) :
    boundary h A p = boundary h A q ↔ ∃ t : A ⟶ S.X₂, t ≫ S.g = p - q := by
  rw [← sub_eq_zero,← map_sub,boundary_zero]

theorem onto (A : C) [Injective S.X₂] : Function.Surjective (boundary h A) := by
  intro z
  obtain ⟨x,hx⟩ := Ext.covariant_sequence_exact₁ A h z (Ext.eq_zero_of_injective _) rfl
  obtain ⟨a,rfl⟩ := (Ext.mk₀_bijective A S.X₃).2 x
  exact ⟨a,hx⟩

end ANNS.ChapterII.YonedaExtension
