module

public import ANNS.ChapterII.AbelianSupportsAcyclic
public import ANNS.ChapterII.RestrictCoeffsUnderlying

/-! # ANNS II.3.66, II.3.69–73. The additive version on the whole space agrees with mathlib Ext, including all boundaries. -/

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
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
variable {F G : AbSheaf X}

def toExt (X : TopCat.{u}) (q : ℕ) :
    ordinary (⊤ : Opens X) q ≅ Sheaf.functorH.{u} (Opens.grothendieckTopology X) q :=
  ordinary_restore ⊤ q ≪≫
    CategoryTheory.Functor.isoWhiskerLeft (restore X) (Underlying.functorIso (Z X) q)

theorem ext_apply (q : ℕ) (z : (ordinary ⊤ q).obj F) :
    (toExt X q).hom.app F z =
      Underlying.compare ((restore X).obj F) q ((ordinary_restore ⊤ q).hom.app F z) := rfl

theorem ext_zero (z : (ordinary ⊤ 0).obj F) :
    (toExt X 0).hom.app F z =
      (Sheaf.H.equiv₀.{u} F (isTerminalTop (α := Opens X))).symm
        ((evaluate (⊤ : Opens X)).rightDerivedZeroIsoSelf.hom.app F z) := by
  have h : (ordinary_restore ⊤ 0).hom.app F ≫ (under (Z X) ⊤).map
      ((sheafCohomology_zero X (Z X) ⊤).hom.app ((restore X).obj F)) =
      (evaluate (⊤ : Opens X)).rightDerivedZeroIsoSelf.hom.app F :=
    (DerivedSquare.zero (restore X) (under (Z X) ⊤) (F := evaluate (⊤ : Opens X))
      (G := SheafOfModules.evaluation (Z X) (op ⊤))
      (Iso.refl _) (ordinary_injective ⊤) F).trans (Category.comp_id _)
  rw [ext_apply,Restriction.compare_zero]
  have he := ConcreteCategory.congr_hom h z
  exact congrArg (Sheaf.H.equiv₀.{u} F (isTerminalTop (α := Opens X))).symm he

theorem ext_boundary {C : ShortComplex (AbSheaf X)} (h : C.ShortExact) (q : ℕ)
    (z : (ordinary ⊤ q).obj C.X₃) :
    (toExt X (q+1)).hom.app C.X₁ (derivedBoundary (evaluate (⊤ : Opens X)) h q z) =
      connectingS h q ((toExt X q).hom.app C.X₃ z) := by
  have k : derivedBoundary (evaluate (⊤ : Opens X)) h q ≫ (ordinary_restore ⊤ (q+1)).hom.app C.X₁ =
      (ordinary_restore ⊤ q).hom.app C.X₃ ≫ (under (Z X) ⊤).map
        (Underlying.δ (h.map_of_exact (restore X)) q) :=
    DerivedSquare.derived_boundary (restore X) (under (Z X) ⊤) (F := evaluate (⊤ : Opens X))
      (G := SheafOfModules.evaluation (Z X) (op ⊤)) (Iso.refl _)
      (ordinary_injective ⊤) h q
  have he := ConcreteCategory.congr_hom k z
  rw [ext_apply,ext_apply]
  exact (congrArg (Underlying.compare ((restore X).obj C.X₁) (q+1)) he).trans
    (Underlying.compare_δ (h.map_of_exact (restore X)) q _)

end ANNS.ChapterII.SheafModules.AbelianSupports
