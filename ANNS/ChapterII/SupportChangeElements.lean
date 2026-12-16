module

public import ANNS.ChapterII.CompactMVSheaf

/-! # ANNS II.3.68–73. Exactness of the support sequence in elementwise form. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.SheafModules

universe u
namespace Elementwise
variable {A B C D E : AddCommGrpCat.{u}}

theorem exact_iff (f : A ⟶ B) (g : B ⟶ C) (h : ExactPair f g) (y : B) :
    g y = 0 ↔ ∃ x, f x = y := by
  obtain ⟨w,e⟩ := h
  refine ⟨(ShortComplex.ab_exact_iff _).mp e y,?_⟩
  rintro ⟨x,rfl⟩
  exact ConcreteCategory.congr_hom w x

def assemble (x : B) (y : C) : ↑(B ⊞ C) :=
  (biprod.inl : B ⟶ B ⊞ C) x + (biprod.inr : C ⟶ B ⊞ C) y

theorem first (x : B) (y : C) : (biprod.fst : B ⊞ C ⟶ B) (assemble x y) = x := by
  rw [assemble,map_add,← AddCommGrpCat.comp_apply,← AddCommGrpCat.comp_apply,
    biprod.inl_fst,biprod.inr_fst]
  exact add_zero x

theorem second (x : B) (y : C) : (biprod.snd : B ⊞ C ⟶ C) (assemble x y) = y := by
  rw [assemble,map_add,← AddCommGrpCat.comp_apply,← AddCommGrpCat.comp_apply,
    biprod.inl_snd,biprod.inr_snd]
  exact zero_add y

theorem assemble_surjective (z : ↑(B ⊞ C)) : ∃ x : B, ∃ y : C, assemble x y = z :=
  ⟨(biprod.fst : B ⊞ C ⟶ B) z,(biprod.snd : B ⊞ C ⟶ C) z,
    ConcreteCategory.congr_hom (biprod.total (X := B) (Y := C)) z⟩

theorem desc (f : B ⟶ D) (g : C ⟶ D) (x : B) (y : C) :
    biprod.desc f (-g) (assemble x y) = f x - g y := by
  rw [assemble,map_add,← AddCommGrpCat.comp_apply,← AddCommGrpCat.comp_apply,
    biprod.inl_desc,biprod.inr_desc]
  exact (sub_eq_add_neg _ _).symm

theorem lift (p : A ⟶ B) (q : A ⟶ C) (a : A) :
    biprod.lift p q a = assemble (p a) (q a) :=
  MayerVietoris.ext_pair ((ConcreteCategory.congr_hom (biprod.lift_fst p q) a).trans
    (first _ _).symm) ((ConcreteCategory.congr_hom (biprod.lift_snd p q) a).trans
      (second _ _).symm)

theorem match_iff (p : A ⟶ B) (q : A ⟶ C) (f : B ⟶ D) (g : C ⟶ D)
    (h : ExactPair (biprod.lift p q) (biprod.desc f (-g))) (x : B) (y : C) :
    f x = g y ↔ ∃ a, p a = x ∧ q a = y := by
  rw [← sub_eq_zero,← desc,exact_iff _ _ h]
  constructor
  · rintro ⟨a,e⟩
    rw [lift] at e
    refine ⟨a,?_,?_⟩
    · exact (first _ _).symm.trans ((congrArg (biprod.fst : B ⊞ C ⟶ B) e).trans (first _ _))
    · exact (second _ _).symm.trans ((congrArg (biprod.snd : B ⊞ C ⟶ C) e).trans (second _ _))
  · rintro ⟨a,rfl,rfl⟩
    exact ⟨a,lift p q a⟩

theorem difference_iff (f : B ⟶ D) (g : C ⟶ D) (d : D ⟶ E)
    (h : ExactPair (biprod.desc f (-g)) d) (z : D) :
    d z = 0 ↔ ∃ x y, f x - g y = z := by
  rw [exact_iff _ _ h]
  constructor
  · rintro ⟨b,rfl⟩
    obtain ⟨x,y,rfl⟩ := assemble_surjective b
    exact ⟨x,y,(desc _ _ _ _).symm⟩
  · rintro ⟨x,y,rfl⟩
    exact ⟨_,desc _ _ _ _⟩

theorem kernel_iff (d : D ⟶ A) (p : A ⟶ B) (q : A ⟶ C)
    (h : ExactPair d (biprod.lift p q)) (x : A) :
    p x = 0 ∧ q x = 0 ↔ ∃ z, d z = x := by
  rw [← exact_iff _ _ h,lift]
  constructor
  · rintro ⟨e,r⟩
    rw [e,r,assemble,map_zero,map_zero,add_zero]
  · intro e
    exact ⟨(first _ _).symm.trans ((congrArg (biprod.fst : B ⊞ C ⟶ B) e).trans (map_zero _)),
      (second _ _).symm.trans ((congrArg (biprod.snd : B ⊞ C ⟶ C) e).trans (map_zero _))⟩

end Elementwise

end ANNS.ChapterII.SheafModules
