module

public import ANNS.ChapterII.UniversalMorphisms

/-! # ANNS II.3.15: the functor and adjunction determined by chosen universal morphisms -/

@[expose] public section
noncomputable section

open CategoryTheory

namespace ANNS.ChapterII

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
    (G : D ⥤ C) (R : C → D) (η : ∀ X, X ⟶ G.obj (R X))
    (h : ∀ X, UniversalFrom G X (R X) (η X))

theorem universalFromEquiv_naturality (X : C) {Y Y' : D}
    (g : Y ⟶ Y') (f : R X ⟶ Y) :
    universalFromEquiv (h X) Y' (f ≫ g) = universalFromEquiv (h X) Y f ≫ G.map g := by
  simp only [universalFromEquiv_apply, G.map_comp, Category.assoc]

/-- II.3.15: the object assignment is exactly the chosen one, not a newly chosen
representing object. Mathlib constructs the action on morphisms and its laws. -/
@[implicit_reducible] def proposition_3_15_functor : C ⥤ D :=
  Adjunction.leftAdjointOfEquiv (fun X Y => universalFromEquiv (h X) Y)
    (fun X _ _ g f => universalFromEquiv_naturality G R η h X g f)

theorem proposition_3_15_obj (X : C) :
    (proposition_3_15_functor G R η h).obj X = R X := rfl

theorem proposition_3_15_map {X X' : C} (a : X ⟶ X') :
    η X ≫ G.map ((proposition_3_15_functor G R η h).map a) = a ≫ η X' := by
  change universalFromEquiv (h X) (R X')
      ((universalFromEquiv (h X) (R X')).symm
        (a ≫ universalFromEquiv (h X') (R X') (𝟙 _))) = _
  rw [Equiv.apply_symm_apply, universalFromEquiv_apply, G.map_id, Category.comp_id]

/-- The literal chosen family of universal morphisms is the natural unit. -/
def proposition_3_15_unit : 𝟭 C ⟶ proposition_3_15_functor G R η h ⋙ G where
  app := η
  naturality _ _ a := (proposition_3_15_map G R η h a).symm

theorem proposition_3_15_unit_app (X : C) :
    (proposition_3_15_unit G R η h).app X = η X := rfl

/-- Uniqueness of every map on the fixed object assignment proves uniqueness
of the functor extending that assignment with the prescribed natural unit. -/
theorem proposition_3_15_map_unique {X X' : C} (a : X ⟶ X') (f : R X ⟶ R X')
    (hf : η X ≫ G.map f = a ≫ η X') :
    f = (proposition_3_15_functor G R η h).map a :=
  (universalFromEquiv (h X) (R X')).injective
    (hf.trans (proposition_3_15_map G R η h a).symm)

/-- The same Hom equivalences give an actual mathlib adjunction. -/
def proposition_3_15_adjunction : proposition_3_15_functor G R η h ⊣ G :=
  Adjunction.adjunctionOfEquivLeft (fun X Y => universalFromEquiv (h X) Y)
    (fun X _ _ g f => universalFromEquiv_naturality G R η h X g f)

theorem proposition_3_15_homEquiv (X : C) (Y : D) (f : R X ⟶ Y) :
    (proposition_3_15_adjunction G R η h).homEquiv X Y f = η X ≫ G.map f := by
  simp [proposition_3_15_adjunction, Adjunction.adjunctionOfEquivLeft,
    universalFromEquiv_apply]

theorem proposition_3_15_adjunction_unit (X : C) :
    (proposition_3_15_adjunction G R η h).unit.app X = η X := by
  have hh := proposition_3_15_homEquiv G R η h X (R X) (𝟙 _)
  rw [Adjunction.homEquiv_apply] at hh
  erw [G.map_id, Category.comp_id] at hh
  exact hh.trans (Category.comp_id (η X))

/-- The two-variable naturality formula printed after II.3.15. -/
theorem proposition_3_15_naturality {X X' : C} {Y Y' : D}
    (a : X' ⟶ X) (b : Y ⟶ Y') (f : R X ⟶ Y) :
    universalFromEquiv (h X') Y'
      ((proposition_3_15_functor G R η h).map a ≫ f ≫ b) =
      a ≫ universalFromEquiv (h X) Y f ≫ G.map b := by
  simp only [universalFromEquiv_apply, G.map_comp]
  rw [← Category.assoc, proposition_3_15_map]
  simp only [Category.assoc]

end ANNS.ChapterII
