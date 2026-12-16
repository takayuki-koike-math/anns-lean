module

public import ANNS.ChapterII.IntrinsicDerived

/-! # ANNS II.3.74. Module-valued extension by zero, in all degrees and in degree zero. -/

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

theorem toCompact (U : Opens X) : (withinOpen U).sets ⊆ (Supports.compact X).sets :=
  fun _ h ↦ h.1

def extension (i : U ≤ V) (q : ℕ) : localModules R U q ⟶ localModules R V q :=
  (modules R U q).inv ≫ enlargeH R (inclusion_sets i) q ≫ (modules R V q).hom

def extensionTop (U : Opens X) (q : ℕ) : localModules R U q ⟶ compactCohomology R q :=
  (modules R U q).inv ≫ enlargeH R (toCompact U) q

theorem extend_eq (i : U ≤ V) (q : ℕ) :
    extend R F i q = (underlying R ⊤).map ((extension R i q).app F) := by
  rw [extend,extendH_eq,extension,NatTrans.comp_app,NatTrans.comp_app,
    CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_comp]
  rfl

theorem toAmbient_eq (q : ℕ) :
    toAmbient R F W q = (underlying R ⊤).map ((extensionTop R W q).app F) := by
  rw [toAmbient,extendH_eq]
  change (underlying R ⊤).map _ ≫
      (underlying R ⊤).map _ ≫ (underlying R ⊤).map ((enlargeH R top_sets q).app F) = _
  rw [← CategoryTheory.Functor.map_comp _ _ ((enlargeH R top_sets q).app F),
    ← NatTrans.comp_app,enlargeH_comp,← CategoryTheory.Functor.map_comp]
  rfl

def extendSections (i : U ≤ V) : localFunctor R U ⟶ localFunctor R V :=
  (restrictIso R U).inv ≫ enlargeSupport R (inclusion_sets i) ≫ (restrictIso R V).hom

def extendSectionsTop (U : Opens X) : localFunctor R U ⟶ gamma R (Supports.compact X) :=
  (restrictIso R U).inv ≫ enlargeSupport R (toCompact U)

theorem extension_zero (i : U ≤ V) :
    (extension R i 0).app F ≫ (localZero R V).hom.app F =
      (localZero R U).hom.app F ≫ (extendSections R i).app F := by
  simp only [extension,extendSections,NatTrans.comp_app,Category.assoc,modules_zero]
  rw [← Category.assoc ((enlargeH R _ _).app F),enlargeH_zero,Category.assoc,
    ← Category.assoc,modules_zero_inv,Category.assoc]

theorem extensionTop_zero :
    (extensionTop R W 0).app F ≫ (support_zero R (Supports.compact X)).hom.app F =
      (localZero R W).hom.app F ≫ (extendSectionsTop R W).app F := by
  rw [extensionTop,NatTrans.comp_app,Category.assoc,enlargeH_zero,
    ← Category.assoc,modules_zero_inv,Category.assoc]
  rfl

theorem extensionTop_res (s : (localFunctor R W).obj F) :
    res R F (le_top : (ambient W).obj ⊤ ≤ ⊤)
      ((extendSectionsTop R W).app F s).val = s.val :=
  extension_by_zero_val R W F s

theorem extensionTop_support (s : (localFunctor R W).obj F) :
    supp R ((extendSectionsTop R W).app F s).val ⊆ (W : Set X) :=
  (((restrictIso R W).inv.app F) s).property.2

end ANNS.ChapterII.SheafModules.CompactMV.Intrinsic
