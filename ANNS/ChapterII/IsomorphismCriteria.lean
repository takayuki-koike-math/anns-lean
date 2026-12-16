module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

/-! # ANNS II.3.3–4. Two-sided inverses and the underlying maps -/

@[expose] public section
noncomputable section

open CategoryTheory

namespace ANNS.ChapterII

universe u v w

variable {C : Type u} [Category.{v} C] {X Y Z : C}

/-- Both equations and uniqueness of the inverse, in the order of II.3.3. -/
theorem definition_3_3 (f : X ⟶ Y) :
    IsIso f ↔ ∃! g : Y ⟶ X, f ≫ g = 𝟙 X ∧ g ≫ f = 𝟙 Y := by
  constructor
  · intro h
    exact ⟨inv f, ⟨IsIso.hom_inv_id f, IsIso.inv_hom_id f⟩,
      fun _ h' ↦ (IsIso.inv_eq_of_hom_inv_id h'.1).symm⟩
  · exact fun h ↦ ⟨h.exists⟩

theorem definition_3_3_objects : Nonempty (X ≅ Y) ↔ ∃ f : X ⟶ Y, IsIso f :=
  ⟨fun ⟨e⟩ ↦ ⟨e.hom, inferInstance⟩, fun ⟨f, _⟩ ↦ ⟨asIso f⟩⟩

theorem remark_3_4_ab {A B : AddCommGrpCat.{u}} (f : A ⟶ B) :
    IsIso f ↔ Function.Injective f ∧ Function.Surjective f :=
  ConcreteCategory.isIso_iff_bijective f

theorem remark_3_4_mod {R : Type u} [Ring R] {A B : ModuleCat.{w} R} (f : A ⟶ B) :
    IsIso f ↔ Function.Injective f ∧ Function.Surjective f :=
  ConcreteCategory.isIso_iff_bijective f

theorem remark_3_4_mono (f : X ⟶ Y) [Mono f] (a b : Z ⟶ X) :
    a ≫ f = b ≫ f ↔ a = b := cancel_mono f

theorem remark_3_4_epi (f : X ⟶ Y) [Epi f] (a b : Y ⟶ Z) :
    f ≫ a = f ≫ b ↔ a = b := cancel_epi f

end ANNS.ChapterII
