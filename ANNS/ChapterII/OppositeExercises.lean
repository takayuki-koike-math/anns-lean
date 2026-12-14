module

public import Mathlib.CategoryTheory.Opposites

/-!
# ANNS II.3.1 and Mini-Exercise II.3.2

Appendix pp. 872--873 defines opposite composition by reversing the order.
Mathlib's actual opposite category has exactly these operations. Double opposition
is expressed by its canonical equivalence, with literal formulas on objects and
morphisms, rather than an equality of the underlying tagged types.
-/

@[expose] public section

open CategoryTheory Opposite

namespace ANNS.ChapterII

universe u v

variable (C : Type u) [Category.{v} C]

/-- II.3.1: the actual opposite category, reusing mathlib's category instance. -/
abbrev example_3_1 : Category.{v} Cᵒᵖ := inferInstance

/-- II.3.2: the identity remains the same after removing the opposite tag. -/
theorem mini_exercise_3_2_id (X : Cᵒᵖ) : (𝟙 X).unop = 𝟙 (unop X) := rfl

/-- II.3.2: composition is precisely the reversed composition in `C`. -/
theorem mini_exercise_3_2_comp {X Y Z : Cᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).unop = g.unop ≫ f.unop := rfl

/-- Both opposite identity laws, using the actual category structure. -/
theorem mini_exercise_3_2_identity_laws {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    (𝟙 X) ≫ f = f ∧ f ≫ (𝟙 Y) = f := ⟨Category.id_comp f, Category.comp_id f⟩

/-- Associativity in the actual opposite category. -/
theorem mini_exercise_3_2_associativity {W X Y Z : Cᵒᵖ}
    (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) :
    (f ≫ g) ≫ h = f ≫ (g ≫ h) := Category.assoc f g h

/-- II.3.2: reversal twice recovers the original category canonically. -/
def mini_exercise_3_2 : Cᵒᵖᵒᵖ ≌ C := CategoryTheory.opOpEquivalence C

theorem mini_exercise_3_2_obj (X : Cᵒᵖᵒᵖ) :
    (mini_exercise_3_2 C).functor.obj X = unop (unop X) := rfl

theorem mini_exercise_3_2_map {X Y : Cᵒᵖᵒᵖ} (f : X ⟶ Y) :
    (mini_exercise_3_2 C).functor.map f = f.unop.unop := rfl

theorem mini_exercise_3_2_inverse_obj (X : C) :
    (mini_exercise_3_2 C).inverse.obj X = op (op X) := rfl

theorem mini_exercise_3_2_inverse_map {X Y : C} (f : X ⟶ Y) :
    (mini_exercise_3_2 C).inverse.map f = f.op.op := rfl

end ANNS.ChapterII
