module

public import ANNS.ChapterII.AbelianSupportsComparison

/-! # ANNS II.3.66, II.3.69–73. Compatibility with the canonical identifications in degree zero and all connecting morphisms. -/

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

theorem supported_zero (M : SheafOfModules.{u} R) :
    (supported_comparison Φ R 0).hom.app M ≫
      (Γ Φ).rightDerivedZeroIsoSelf.hom.app ((toTopSheaf R).obj M) =
    (under R ⊤).map ((support_zero R Φ).hom.app M) :=
  (DerivedSquare.side_zero (toTopSheaf R) (under R ⊤)
    (supported_sections Φ R) (supported_acyclic Φ R) M).trans (Category.comp_id _)

theorem supported_boundary {C : ShortComplex (SheafOfModules.{u} R)}
    (h : C.ShortExact) (q : ℕ) :
    (under R ⊤).map (derivedBoundary (gamma R Φ) h q) ≫
      (supported_comparison Φ R (q+1)).hom.app C.X₁ =
    (supported_comparison Φ R q).hom.app C.X₃ ≫
      derivedBoundary (Γ Φ) (h.map_of_exact (toTopSheaf R)) q :=
  DerivedSquare.side_boundary (toTopSheaf R) (under R ⊤)
    (supported_sections Φ R) (supported_acyclic Φ R) h q

theorem ordinary_zero (U : Opens X) (M : SheafOfModules.{u} R) :
    (ordinary_comparison R U 0).hom.app M ≫
      (evaluate U).rightDerivedZeroIsoSelf.hom.app ((toTopSheaf R).obj M) =
    (under R U).map ((sheafCohomology_zero X R U).hom.app M) :=
  (DerivedSquare.side_zero (toTopSheaf R) (under R U)
    (ordinary_sections R U) (ordinary_acyclic R U) M).trans (Category.comp_id _)

theorem ordinary_boundary (U : Opens X) {C : ShortComplex (SheafOfModules.{u} R)}
    (h : C.ShortExact) (q : ℕ) :
    (under R U).map (derivedBoundary (SheafOfModules.evaluation R (op U)) h q) ≫
      (ordinary_comparison R U (q+1)).hom.app C.X₁ =
    (ordinary_comparison R U q).hom.app C.X₃ ≫
      derivedBoundary (evaluate U) (h.map_of_exact (toTopSheaf R)) q :=
  DerivedSquare.side_boundary (toTopSheaf R) (under R U)
    (ordinary_sections R U) (ordinary_acyclic R U) h q

end ANNS.ChapterII.SheafModules.AbelianSupports
