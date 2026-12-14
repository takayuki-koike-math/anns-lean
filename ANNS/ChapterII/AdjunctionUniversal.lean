module

public import ANNS.ChapterII.UniversalMorphisms

/-! # The unit and counit as the universal morphisms following ANNS II.3.16 -/

@[expose] public section

open CategoryTheory

namespace ANNS.ChapterII

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
    {F : C ⥤ D} {G : D ⥤ C} (a : F ⊣ G)

theorem adjunction_universalFrom (X : C) :
    UniversalFrom G X (F.obj X) (a.unit.app X) := by
  intro Y f
  refine ⟨(a.homEquiv X Y).symm f, (a.homEquiv X Y).apply_symm_apply f, ?_⟩
  intro g hg
  exact (a.homEquiv X Y).injective (hg.trans ((a.homEquiv X Y).apply_symm_apply f).symm)

theorem adjunction_universalTo (Y : D) :
    UniversalTo F Y (G.obj Y) (a.counit.app Y) := by
  intro X f
  refine ⟨a.homEquiv X Y f, (a.homEquiv X Y).symm_apply_apply f, ?_⟩
  intro g hg
  exact (a.homEquiv X Y).symm.injective
    (hg.trans ((a.homEquiv X Y).symm_apply_apply f).symm)

end ANNS.ChapterII
