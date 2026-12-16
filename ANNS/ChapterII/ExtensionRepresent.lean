module

public import ANNS.ChapterII.ExtensionMorphism

/-! # ANNS II.3.47, II.3.108. Realize each class by a short exact sequence with the specified endpoints. -/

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

/-- Extensions with fixed end objects. A morphism over both identities is an isomorphism. -/
structure Row (A B : C) where
  middle : C
  i : B ⟶ middle
  p : middle ⟶ A
  zero : i ≫ p = 0
  short : (ShortComplex.mk i p zero).ShortExact

namespace Row
variable (E D : Row A B)

abbrev sc : ShortComplex C := ShortComplex.mk E.i E.p E.zero

def Equivalent : Prop := ∃ b : E.middle ≅ D.middle,
  E.i ≫ b.hom = D.i ∧ b.hom ≫ D.p = E.p

variable [HasExt.{w} C]

def cls : Ext.{w} A B 1 := E.short.extClass

variable [EnoughInjectives C]

theorem equal_iff : E.cls = D.cls ↔ E.Equivalent D := by
  have e := iso_iff E.short D.short (Iso.refl B) (Iso.refl A)
  simp only [Iso.refl_hom,Ext.comp_mk₀_id,Ext.mk₀_id_comp,Category.id_comp,Category.comp_id] at e
  exact e.trans (exists_congr fun _ ↦ and_congr eq_comm Iff.rfl)

def ofArrow (g : A ⟶ (embedding B).X₃) : Row A B where
  middle := (seq g).X₂
  i := left g
  p := (seq g).g
  zero := left_snd g
  short := exact (embedded B) g

theorem exists_row (e : Ext.{w} A B 1) : ∃ E : Row A B, E.cls = e := by
  have : Injective (embedding B).X₂ := inferInstanceAs (Injective (Injective.under B))
  obtain ⟨g,hg⟩ := onto (embedded B) A e
  exact ⟨ofArrow g,(class_seq (embedded B) g).trans hg⟩

end Row

end ANNS.ChapterII.YonedaExtension
