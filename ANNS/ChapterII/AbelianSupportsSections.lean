module

public import ANNS.ChapterII.ConstantModulesRestore
public import ANNS.ChapterII.RestrictCoeffsMaps

/-! # ANNS II.3.66, II.3.69–73. Sections with supports for arbitrary sheaves of abelian groups, computed on actual germs. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.SheafModules.AbelianSupports

universe u
open FunctionRegularity ConstantRing
open OrderedCech (AbSheaf)
attribute [local instance] ANNS.ChapterII.sections_additive lemma_3_69 OrderedCech.Comparison.enough
variable {X : TopCat.{u}} (Φ : Supports X)

abbrev under (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (U : Opens X) :=
  forget₂ (ModuleCat.{u} (R.obj.obj (op U))) AddCommGrpCat.{u}

abbrev Z (X : TopCat.{u}) := (integers X).sheaf

abbrev Γ : AbSheaf X ⥤ AddCommGrpCat.{u} :=
  restore X ⋙ gamma (Z X) Φ ⋙ under (Z X) ⊤

abbrev evaluate (U : Opens X) : AbSheaf X ⥤ AddCommGrpCat.{u} :=
  restore X ⋙ SheafOfModules.evaluation (Z X) (op U) ⋙ under (Z X) U

def support (F : AbSheaf X) (s : F.obj.obj (op ⊤)) : Set X :=
  {x | TopCat.Presheaf.germ F.obj ⊤ x trivial s ≠ 0}

theorem support_eq (F : AbSheaf X) (s : F.obj.obj (op ⊤)) :
    supp (Z X) (F := (restore X).obj F) s = support F s := by
  ext x
  change family (Z X) ((restore X).obj F) s x ≠ 0 ↔ _
  rw [family_eq _ _ _ _ trivial]
  rfl

theorem closed (F : AbSheaf X) (s : F.obj.obj (op ⊤)) : IsClosed (support F s) := by
  rw [← support_eq]
  exact supp_closed (Z X) _

def includeSections (F : AbSheaf X) : (Γ Φ).obj F →+ F.obj.obj (op ⊤) where
  toFun s := (show supported (Z X) Φ ((restore X).obj F) from s).val
  map_zero' := rfl
  map_add' _ _ := rfl

theorem injective (F : AbSheaf X) : Function.Injective (includeSections Φ F) :=
  fun _ _ h ↦ Subtype.ext h

theorem range_iff (F : AbSheaf X) (s : F.obj.obj (op ⊤)) :
    s ∈ Set.range (includeSections Φ F) ↔ support F s ∈ Φ.sets := by
  rw [← support_eq]
  constructor
  · rintro ⟨x,rfl⟩
    exact (show supported (Z X) Φ ((restore X).obj F) from x).property
  · exact fun h ↦ ⟨(⟨s,h⟩ : supported (Z X) Φ ((restore X).obj F)),rfl⟩

theorem include_natural {F G : AbSheaf X} (f : F ⟶ G) (s : (Γ Φ).obj F) :
    includeSections Φ G ((Γ Φ).map f s) = f.hom.app (op ⊤) (includeSections Φ F s) := rfl

abbrev H (q : ℕ) := (Γ Φ).rightDerived q

abbrev ordinary (U : Opens X) (q : ℕ) := (evaluate U).rightDerived q

def zero : H Φ 0 ≅ Γ Φ := (Γ Φ).rightDerivedZeroIsoSelf

end ANNS.ChapterII.SheafModules.AbelianSupports
