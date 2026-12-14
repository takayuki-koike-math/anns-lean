module

public import ANNS.ChapterII.Limits

/-! # ANNS II.3.35: the actual filtered-colimit/finite-limit comparison

The source orders the variables as (filtered, finite); mathlib orders them
as (finite, filtered). We use the actual swap functor. The displayed map is
mathlib's canonical comparison, with its projection formula retained.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits Functor

namespace ANNS.ChapterII

universe u v
variable {I : Type u} [SmallCategory I] [IsFiltered I]
    {J : Type v} [SmallCategory J] [FinCategory J]
    (F : I × J ⥤ Type u)

theorem proposition_3_35_universe_general :
    Function.Bijective (colimitLimitToLimitColimit (CategoryTheory.Prod.swap J I ⋙ F)) :=
  ⟨colimitLimitToLimitColimit_injective _, colimitLimitToLimitColimit_surjective _⟩

def proposition_3_35_iso :
    colimit (curry.obj (CategoryTheory.Prod.swap I J ⋙
      (CategoryTheory.Prod.swap J I ⋙ F)) ⋙ lim) ≅
      limit (curry.obj (CategoryTheory.Prod.swap J I ⋙ F) ⋙ colim) :=
  asIso (colimitLimitToLimitColimit (CategoryTheory.Prod.swap J I ⋙ F))

theorem proposition_3_35_projection (i : I) (j : J) :
    colimit.ι (curry.obj (CategoryTheory.Prod.swap I J ⋙
      (CategoryTheory.Prod.swap J I ⋙ F)) ⋙ lim) i ≫
      (proposition_3_35_iso F).hom ≫
        limit.π (curry.obj (CategoryTheory.Prod.swap J I ⋙ F) ⋙ colim) j =
    limit.π ((curry.obj (CategoryTheory.Prod.swap I J ⋙
      (CategoryTheory.Prod.swap J I ⋙ F))).obj i) j ≫
      colimit.ι ((curry.obj (CategoryTheory.Prod.swap J I ⋙ F)).obj j) i := by
  exact ι_colimitLimitToLimitColimit_π (CategoryTheory.Prod.swap J I ⋙ F) j i

end ANNS.ChapterII
