module

public import ANNS.ChapterII.IsomorphismCriteria
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.CategoryTheory.Category.Preorder

/-! # ANNS II.3.5, 6, 8, 9. Functors and diagrams -/

@[expose] public section
noncomputable section

open CategoryTheory Opposite

namespace ANNS.ChapterII

universe u v w

variable {C : Type u} [Category.{v} C] {X Y Z : C}

abbrev example_3_5 (C : Type u) [Category.{v} C] : C ⥤ C := 𝟭 C

theorem example_3_5_obj (X : C) : (example_3_5 C).obj X = X := rfl

theorem example_3_5_map (f : X ⟶ Y) : (example_3_5 C).map f = f := rfl

abbrev example_3_6_grp : GrpCat.{u} ⥤ Type u := forget GrpCat

abbrev example_3_6_mod (R : Type u) [Ring R] : ModuleCat.{w} R ⥤ AddCommGrpCat.{w} :=
  forget₂ _ _

theorem example_3_6_grp_apply {G H : GrpCat.{u}} (f : G ⟶ H) (x : G) :
    example_3_6_grp.map f x = f x := rfl

theorem example_3_6_mod_apply {R : Type u} [Ring R] {A B : ModuleCat.{w} R}
    (f : A ⟶ B) (x : A) : (example_3_6_mod R).map f x = f x := rfl

abbrev example_3_8 (I : Type w) [SmallCategory I] (C : Type u) [Category.{v} C] :=
  I ⥤ C

theorem example_3_8_order {I : Type w} [Preorder I] (F : I ⥤ C) {i j k : I}
    (h : i ≤ j) (h' : j ≤ k) :
    F.map (homOfLE h) ≫ F.map (homOfLE h') = F.map (homOfLE (h.trans h')) := by
  rw [← F.map_comp, homOfLE_comp]

abbrev example_3_9_covariant (X : C) : C ⥤ Type v := coyoneda.obj (op X)
abbrev example_3_9_contravariant (X : C) : Cᵒᵖ ⥤ Type v := yoneda.obj X

theorem example_3_9_postcompose (h : Y ⟶ Z) (f : X ⟶ Y) :
    (example_3_9_covariant X).map h f = f ≫ h := rfl

theorem example_3_9_precompose (h : Y ⟶ Z) (f : Z ⟶ X) :
    (example_3_9_contravariant X).map h.op f = h ≫ f := rfl

end ANNS.ChapterII
