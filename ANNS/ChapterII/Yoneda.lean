module

public import Mathlib.CategoryTheory.Yoneda

/-! # ANNS II.3.14: both forms of the Yoneda lemma

The equivalences are actual reusable maps, not just existence statements. Universes are
explicit: `Type v` is the universe of sets used for the hom-sets of the category.
-/

@[expose] public section

open CategoryTheory Opposite

namespace ANNS.ChapterII

universe v u
variable {C : Type u} [Category.{v} C]

/-- ANNS Theorem II.3.14, the covariant form displayed first in the text. -/
def theorem_3_14 (R : C) (H : C ⥤ Type v) :
    (coyoneda.obj (op R) ⟶ H) ≃ H.obj R := coyonedaEquiv

/-- The printed evaluation formula in ANNS Theorem II.3.14. -/
theorem theorem_3_14_apply (R : C) (H : C ⥤ Type v)
    (τ : coyoneda.obj (op R) ⟶ H) : theorem_3_14 R H τ = τ.app R (𝟙 R) := rfl

/-- The inverse formula in ANNS Theorem II.3.14. -/
theorem theorem_3_14_inverse (R : C) (H : C ⥤ Type v) (x : H.obj R)
    (Y : C) (f : R ⟶ Y) :
    ((theorem_3_14 R H).symm x).app Y f = H.map f x := rfl

/-- ANNS Theorem II.3.14, the contravariant form. -/
def theorem_3_14_dual (R : C) (K : Cᵒᵖ ⥤ Type v) :
    (yoneda.obj R ⟶ K) ≃ K.obj (op R) := yonedaEquiv

/-- Naturality in the target functor, used in the applications after II.3.14. -/
theorem theorem_3_14_naturality {R : C} {H K : C ⥤ Type v}
    (τ : coyoneda.obj (op R) ⟶ H) (η : H ⟶ K) :
    theorem_3_14 R K (τ ≫ η) = η.app R (theorem_3_14 R H τ) := rfl

end ANNS.ChapterII
