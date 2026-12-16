module

public import ANNS.ChapterII.AbelianSupportsComparison

/-! # ANNS II.3.66, II.3.69–73. Comparison for maps between families of supports and for discarding the condition. -/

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
variable (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

variable {Φ Ψ : Supports X}

def enlarge (h : Φ.sets ⊆ Ψ.sets) : Γ Φ ⟶ Γ Ψ :=
  CategoryTheory.Functor.whiskerLeft (restore X)
    (CategoryTheory.Functor.whiskerRight (enlargeSupport (Z X) h) (under (Z X) ⊤))

def discard (Φ : Supports X) : Γ Φ ⟶ evaluate ⊤ :=
  CategoryTheory.Functor.whiskerLeft (restore X)
    (CategoryTheory.Functor.whiskerRight (discardSupport (Z X) Φ) (under (Z X) ⊤))

theorem discard_app (Φ : Supports X) (F : AbSheaf X) (s : (Γ Φ).obj F) :
    (discard Φ).app F s = includeSections Φ F s := rfl

abbrev map (h : Φ.sets ⊆ Ψ.sets) (q : ℕ) : H Φ q ⟶ H Ψ q :=
  NatTrans.rightDerived (enlarge h) q

abbrev toOrdinary (Φ : Supports X) (q : ℕ) : H Φ q ⟶ ordinary ⊤ q :=
  NatTrans.rightDerived (discard Φ) q

theorem comparison_map (h : Φ.sets ⊆ Ψ.sets) (M : SheafOfModules.{u} R) (q : ℕ) :
    (under R ⊤).map ((enlargeH R h q).app M) ≫ (supported_comparison Ψ R q).hom.app M =
      (supported_comparison Φ R q).hom.app M ≫ (map h q).app ((toTopSheaf R).obj M) :=
  DerivedSquare.side_natural (toTopSheaf R) (under R ⊤)
    (supported_sections Φ R) (supported_acyclic Φ R)
    (supported_sections Ψ R) (supported_acyclic Ψ R)
    (enlargeSupport R h) (enlarge h) (fun _ ↦ rfl) M q

theorem comparison_forget (Φ : Supports X) (M : SheafOfModules.{u} R) (q : ℕ) :
    (under R ⊤).map ((discardH R Φ q).app M) ≫ (ordinary_comparison R ⊤ q).hom.app M =
      (supported_comparison Φ R q).hom.app M ≫ (toOrdinary Φ q).app ((toTopSheaf R).obj M) :=
  DerivedSquare.side_natural (toTopSheaf R) (under R ⊤)
    (supported_sections Φ R) (supported_acyclic Φ R)
    (ordinary_sections R ⊤) (ordinary_acyclic R ⊤)
    (discardSupport R Φ) (discard Φ) (fun _ ↦ rfl) M q

end ANNS.ChapterII.SheafModules.AbelianSupports
