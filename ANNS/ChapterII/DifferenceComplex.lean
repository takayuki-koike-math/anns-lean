module

public import ANNS.ChapterII.PairwiseGluing
public import ANNS.ChapterII.DerivedConnecting

/-! # ANNS II.3.67. The restriction pair and the signed difference -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace MayerVietoris
open SheafModules

section General
variable {C : Type*} [Category* C] [Abelian C] {A B D E : C}

def signed (p : A ⟶ B) (q : A ⟶ D) (f : B ⟶ E) (g : D ⟶ E) (e : p ≫ f = q ≫ g) :
    ShortComplex C :=
  ShortComplex.mk (biprod.lift p q) (biprod.desc f (-g))
    (by rw [biprod.lift_desc,Preadditive.comp_neg,e,add_neg_cancel])

variable {C' : Type*} [Category* C'] [Abelian C'] (T : C ⥤ C') [T.Additive]

attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryProducts

def signed_map (p : A ⟶ B) (q : A ⟶ D) (f : B ⟶ E) (g : D ⟶ E) (e : p ≫ f = q ≫ g) :
    (signed p q f g e).map T ≅ signed (T.map p) (T.map q) (T.map f) (T.map g)
      (by rw [← T.map_comp,← T.map_comp,e]) := by
  refine ShortComplex.isoMk (Iso.refl _) (T.mapBiprod B D) (Iso.refl _) ?_ ?_
  · exact (Category.id_comp _).trans (biprod.map_lift_mapBiprod T B D p q).symm
  · change (T.mapBiprod B D).hom ≫ biprod.desc (T.map f) (-T.map g) =
      T.map (biprod.desc f (-g)) ≫ 𝟙 _
    rw [Category.comp_id,← T.map_neg,biprod.mapBiprod_hom_desc]

end General

section Elementwise
variable {A B D E : AddCommGrpCat.{u}} (p : A ⟶ B) (q : A ⟶ D) (f : B ⟶ E) (g : D ⟶ E)
    (e : p ≫ f = q ≫ g)

theorem ext_pair {x y : ↑(B ⊞ D)} (h : (biprod.fst : B ⊞ D ⟶ B) x = (biprod.fst : B ⊞ D ⟶ B) y)
    (k : (biprod.snd : B ⊞ D ⟶ D) x = (biprod.snd : B ⊞ D ⟶ D) y) : x = y := by
  have total (z : ↑(B ⊞ D)) :
      (biprod.inl : B ⟶ B ⊞ D) ((biprod.fst : B ⊞ D ⟶ B) z) + (biprod.inr : D ⟶ B ⊞ D) ((biprod.snd : B ⊞ D ⟶ D) z) = z :=
    ConcreteCategory.congr_hom (biprod.total (X := B) (Y := D)) z
  exact (total x).symm.trans ((congrArg₂ (· + ·) (congrArg _ h) (congrArg _ k)).trans (total y))

theorem signed_shortExact_of_pair
    (mono : ∀ a b : A, p a = p b → q a = q b → a = b)
    (glue : ∀ (x : B) (y : D), f x = g y → ∃ a, p a = x ∧ q a = y)
    (surj : ∀ z : E, ∃ x y, f x - g y = z) : (signed p q f g e).ShortExact := by
  have h₁ (z : A) : (biprod.fst : B ⊞ D ⟶ B) (biprod.lift p q z) = p z :=
    ConcreteCategory.congr_hom (biprod.lift_fst p q) z
  have h₂ (z : A) : (biprod.snd : B ⊞ D ⟶ D) (biprod.lift p q z) = q z :=
    ConcreteCategory.congr_hom (biprod.lift_snd p q) z
  apply ShortComplex.ShortExact.mk'
  · apply (ShortComplex.ab_exact_iff _).mpr
    intro z hz
    change biprod.desc f (-g) z = 0 at hz
    rw [biprod.desc_eq] at hz
    have h : f ((biprod.fst : B ⊞ D ⟶ B) z) - g ((biprod.snd : B ⊞ D ⟶ D) z) = 0 := by
      rw [sub_eq_add_neg]
      exact hz
    obtain ⟨a,ha,hb⟩ := glue _ _ (sub_eq_zero.mp h)
    exact ⟨a,ext_pair ((h₁ a).trans ha) ((h₂ a).trans hb)⟩
  · apply (AddCommGrpCat.mono_iff_injective _).mpr
    intro a b he
    exact mono a b ((h₁ a).symm.trans ((congrArg _ he).trans (h₁ b)))
      ((h₂ a).symm.trans ((congrArg _ he).trans (h₂ b)))
  · apply (AddCommGrpCat.epi_iff_surjective _).mpr
    intro x
    obtain ⟨a,b,ha⟩ := surj x
    refine ⟨(biprod.inl : B ⟶ B ⊞ D) a + (biprod.inr : D ⟶ B ⊞ D) b,?_⟩
    change biprod.desc f (-g) (_ + _) = x
    rw [map_add,← AddCommGrpCat.comp_apply,← AddCommGrpCat.comp_apply,
      biprod.inl_desc,biprod.inr_desc]
    rw [sub_eq_add_neg] at ha
    exact ha

theorem signed_shortExact
    (mono : ∀ a b : A, p a = p b → q a = q b → a = b)
    (glue : ∀ (x : B) (y : D), f x = g y → ∃ a, p a = x ∧ q a = y)
    (surj : Function.Surjective f) : (signed p q f g e).ShortExact := by
  refine signed_shortExact_of_pair p q f g e mono glue ?_
  intro z
  obtain ⟨a,ha⟩ := surj z
  exact ⟨a,0,by rw [map_zero,sub_zero,ha]⟩

end Elementwise

end MayerVietoris

end ANNS.ChapterII
