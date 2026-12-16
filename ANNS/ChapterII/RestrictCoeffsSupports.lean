module

public import ANNS.ChapterII.RestrictCoeffsExact
public import ANNS.ChapterII.DerivedSquareSide

/-! # ANNS II.3.66, II.3.69–73. Naturality, degree zero and connecting maps for every family of supports. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.SheafModules.Restriction

universe u
variable {X : TopCat.{u}} {R S T : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
    (α : R ⟶ S) (Φ : Supports X)
attribute [local instance] ANNS.ChapterII.sections_additive lemma_3_69
attribute [local instance] left right

def comparison (q : ℕ) :
    cohomologyWithSupports S Φ q ⋙ scalars α ⊤ ≅ change α ⋙ cohomologyWithSupports R Φ q :=
  DerivedSquare.side (change α) (scalars α ⊤) (sections α Φ) (acyclic α Φ) q

theorem zero (M : SheafOfModules.{u} S) :
    (comparison α Φ 0).hom.app M ≫ (support_zero R Φ).hom.app ((change α).obj M) =
      (scalars α ⊤).map ((support_zero S Φ).hom.app M) :=
  (DerivedSquare.side_zero (change α) (scalars α ⊤) (sections α Φ) (acyclic α Φ) M).trans
    (Category.comp_id _)

theorem boundary {C : ShortComplex (SheafOfModules.{u} S)} (h : C.ShortExact) (q : ℕ) :
    (scalars α ⊤).map (derivedBoundary (gamma S Φ) h q) ≫
      (comparison α Φ (q+1)).hom.app C.X₁ =
    (comparison α Φ q).hom.app C.X₃ ≫
      derivedBoundary (gamma R Φ) (h.map_of_exact (change α)) q :=
  DerivedSquare.side_boundary (change α) (scalars α ⊤) (sections α Φ) (acyclic α Φ) h q

def onOpen (U : Opens X) :
    SheafOfModules.evaluation.{u} S (op U) ⋙ scalars α U ≅
      change α ⋙ SheafOfModules.evaluation.{u} R (op U) :=
  Iso.refl _

theorem onOpen_acyclic (U : Opens X) (I : SheafOfModules.{u} S) (_ : Injective I) :
    definition_3_48 (SheafOfModules.evaluation R (op U)) ((change α).obj I) :=
  flabby_acyclic R U (flabby α I (injective_isFlabby S I))

def ordinary (U : Opens X) (q : ℕ) :
    sheafCohomology X S U q ⋙ scalars α U ≅ change α ⋙ sheafCohomology X R U q :=
  DerivedSquare.side (change α) (scalars α U) (onOpen α U) (onOpen_acyclic α U) q

theorem ordinary_zero (U : Opens X) (M : SheafOfModules.{u} S) :
    (ordinary α U 0).hom.app M ≫ (sheafCohomology_zero X R U).hom.app ((change α).obj M) =
      (scalars α U).map ((sheafCohomology_zero X S U).hom.app M) :=
  (DerivedSquare.side_zero (change α) (scalars α U) (onOpen α U) (onOpen_acyclic α U) M).trans
    (Category.comp_id _)

theorem ordinary_boundary (U : Opens X) {C : ShortComplex (SheafOfModules.{u} S)}
    (h : C.ShortExact) (q : ℕ) :
    (scalars α U).map (derivedBoundary (SheafOfModules.evaluation S (op U)) h q) ≫
      (ordinary α U (q+1)).hom.app C.X₁ =
    (ordinary α U q).hom.app C.X₃ ≫
      derivedBoundary (SheafOfModules.evaluation R (op U)) (h.map_of_exact (change α)) q :=
  DerivedSquare.side_boundary (change α) (scalars α U) (onOpen α U) (onOpen_acyclic α U) h q

end ANNS.ChapterII.SheafModules.Restriction
