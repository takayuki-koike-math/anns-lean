module

public import ANNS.ChapterII.IntrinsicExtension
public import ANNS.ChapterII.DerivedSquareHorseshoe
public import ANNS.ChapterII.DerivedSquareZero

/-! # ANNS II.3.74. Compatibility with sections and derived boundaries in the coefficients. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.SheafModules.CompactMV.Intrinsic

universe u

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    (W : Opens X)

open MayerVietoris (res underlying)
open HomologicalComplex
variable [T2Space X]

variable (F : SheafOfModules.{u} R) {U V T : Opens X}

attribute [local instance] lemma_3_69

def localZero : localModules R W 0 ≅ localFunctor R W :=
  CategoryTheory.Functor.isoWhiskerLeft (onOpen R W)
    (CategoryTheory.Functor.isoWhiskerRight
      (support_zero (X := TopCat.of W) (onRing R W) (Supports.compact _))
      (restrictScalars R W))

theorem modules_zero :
    (modules R W 0).hom.app F ≫ (localZero R W).hom.app F =
      (support_zero R (withinOpen W)).hom.app F ≫ (restrictIso R W).hom.app F :=
  DerivedSquare.zero (onOpen R W) (restrictScalars R W)
    (G := compactSections R W) (restrictIso R W) (acyclic R W) F

theorem modules_zero_inv :
    (modules R W 0).inv.app F ≫ (support_zero R (withinOpen W)).hom.app F =
      (localZero R W).hom.app F ≫ (restrictIso R W).inv.app F := by
  rw [← cancel_epi ((modules R W 0).hom.app F),Iso.hom_inv_id_app_assoc,← Category.assoc,
    modules_zero,Category.assoc,Iso.hom_inv_id_app,Category.comp_id]

theorem modules_boundary {T : ShortComplex (SheafOfModules.{u} R)} (hT : T.ShortExact) (q : ℕ) :
    derivedBoundary (gamma R (withinOpen W)) hT q ≫ (modules R W (q+1)).hom.app T.X₁ =
      (modules R W q).hom.app T.X₃ ≫ (restrictScalars R W).map
        (derivedBoundary (compactSections R W) (hT.map_of_exact (onOpen R W)) q) :=
  DerivedSquare.derived_boundary (onOpen R W) (restrictScalars R W)
    (G := compactSections R W) (restrictIso R W) (acyclic R W) hT q

theorem modules_boundary_inv {T : ShortComplex (SheafOfModules.{u} R)}
    (hT : T.ShortExact) (q : ℕ) :
    (restrictScalars R W).map (derivedBoundary (compactSections R W)
      (hT.map_of_exact (onOpen R W)) q) ≫ (modules R W (q+1)).inv.app T.X₁ =
    (modules R W q).inv.app T.X₃ ≫ derivedBoundary (gamma R (withinOpen W)) hT q := by
  erw [← cancel_epi ((modules R W q).hom.app T.X₃),← Category.assoc,← modules_boundary R W hT q,
    Category.assoc,Iso.hom_inv_id_app,Category.comp_id,Iso.hom_inv_id_app_assoc]

end ANNS.ChapterII.SheafModules.CompactMV.Intrinsic
