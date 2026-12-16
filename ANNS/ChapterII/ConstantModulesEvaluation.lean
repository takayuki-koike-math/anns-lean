module

public import ANNS.ChapterII.ConstantModulesRestore
public import ANNS.ChapterII.AbelianSupportsComparison
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.AB

/-! # ANNS II.3.58, II.3.66. Derived sections in the category of sheaves valued in modules, on every open. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 270000
set_option synthInstance.maxHeartbeats 76000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.SheafModules.ConstantRing

universe u
variable {X : TopCat.{u}} {A : Type u} [Ring A]
    {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
    (α : constRing X A ⟶ R.obj)
    [Presheaf.IsLocallyInjective (Opens.grothendieckTopology X) α]
    [Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) α]

abbrev restrict (U : Opens X) : ModuleCat.{u} (R.obj.obj (op U)) ⥤ ModuleCat.{u} A := ModuleCat.restrictScalars.{u} (α.app (op U)).hom

abbrev sections (A : Type u) [Ring A] (U : Opens X) : modules X A ⥤ ModuleCat.{u} A :=
  sheafToPresheaf (Opens.grothendieckTopology X) (ModuleCat A) ⋙
    (CategoryTheory.evaluation (Opens X)ᵒᵖ (ModuleCat.{u} A)).obj (op U)

abbrev H (A : Type u) [Ring A] (U : Opens X) (q : ℕ) := (sections A U).rightDerived q

attribute [local instance] ANNS.ChapterII.sections_additive

instance functor_additive : (functor α).Additive where
  map_add := by intro M N f g; rfl

theorem send_injective {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    [F.IsEquivalence] (Z : C) (hZ : Injective Z) : Injective (F.obj Z) :=
  F.asEquivalence.symm.toAdjunction.map_injective Z hZ

theorem injective (I : SheafOfModules.{u} R) [hi : Injective I] :
    Injective ((functor α).obj I) :=
  send_injective (functor α) I hi

def onOpen (U : Opens X) :
    SheafOfModules.evaluation R (op U) ⋙ restrict α U ≅ functor α ⋙ sections A U :=
  Iso.refl _

theorem acyclic (U : Opens X) (I : SheafOfModules.{u} R) (_ : Injective I) :
    definition_3_48 (sections A U) ((functor α).obj I) := by
  have := injective α I
  exact definition_3_48_injective _ _

end ANNS.ChapterII.SheafModules.ConstantRing
