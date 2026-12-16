module

public import ANNS.ChapterII.IntrinsicLinear
public import ANNS.ChapterII.IntrinsicNatural

/-! # ANNS II.3.74. The extension on cohomology is the morphism of delta functors extending zero extension. -/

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

theorem extension_comp (i : U ≤ V) (j : V ≤ T) (q : ℕ) :
    extension R i q ≫ extension R j q = extension R (i.trans j) q := by
  simp only [extension,Category.assoc,Iso.hom_inv_id_assoc]
  rw [← Category.assoc (enlargeH R (inclusion_sets i) q),enlargeH_comp]

theorem extension_top (i : U ≤ V) (q : ℕ) :
    extension R i q ≫ extensionTop R V q = extensionTop R U q := by
  simp only [extension,extensionTop,Category.assoc,Iso.hom_inv_id_assoc,enlargeH_comp]

theorem extendSections_top (i : U ≤ V) :
    extendSections R i ≫ extendSectionsTop R V = extendSectionsTop R U := by
  simp only [extendSections,extendSectionsTop,Category.assoc,Iso.hom_inv_id_assoc]
  rfl

theorem extendSections_res (i : U ≤ V) (s : (localFunctor R U).obj F) :
    ((extendSections R i).app F s).val =
      res R F (le_top : (ambient V).obj ⊤ ≤ ⊤) ((extendSectionsTop R U).app F s).val := rfl

theorem extensionTop_image (s : (localFunctor R W).obj F) :
    supp R ((extendSectionsTop R W).app F s).val =
      (inc W) '' (supp (X := TopCat.of W) (onRing R W)
        (F := (onOpen R W).obj F) s.val) := by
  rw [support_image R W F s.val]
  have hp : ((extendSectionsTop R W).app F s).val ∈ CS R F ((ambient W).obj ⊤) := by
    have e := extensionTop_support R W F s
    exact ⟨((extendSectionsTop R W).app F s).property,e.trans (ambient_top W).ge⟩
  have hs := supported_res R F (U := (ambient W).obj ⊤) ⟨_,hp⟩
  dsimp only at hs
  rw [extensionTop_res] at hs
  exact hs.symm

variable {C : ShortComplex (SheafOfModules.{u} R)} (hC : C.ShortExact)
attribute [local instance] lemma_3_69

def localBoundary (hC : C.ShortExact) (q : ℕ) :
    (localModules R W q).obj C.X₃ ⟶ (localModules R W (q+1)).obj C.X₁ :=
  (restrictScalars R W).map (derivedBoundary (compactSections R W)
    (hC.map_of_exact (onOpen R W)) q)

theorem extension_boundary (i : U ≤ V) (q : ℕ) :
    localBoundary R U hC q ≫ (extension R i (q+1)).app C.X₁ =
      (extension R i q).app C.X₃ ≫ localBoundary R V hC q := by
  simp only [localBoundary,extension,NatTrans.comp_app,Category.assoc]
  erw [← Category.assoc,modules_boundary_inv R U hC,Category.assoc,
    ← Category.assoc (derivedBoundary _ _ _),enlargeH_boundary R C hC,Category.assoc ((enlargeH R (inclusion_sets i) q).app C.X₃),
    modules_boundary R V hC q]

theorem extensionTop_boundary (q : ℕ) :
    localBoundary R W hC q ≫ (extensionTop R W (q+1)).app C.X₁ =
      (extensionTop R W q).app C.X₃ ≫ derivedBoundary (gamma R (Supports.compact X)) hC q := by
  simp only [localBoundary,extensionTop,NatTrans.comp_app,Category.assoc]
  erw [← Category.assoc,modules_boundary_inv R W hC,Category.assoc,enlargeH_boundary R C hC]

end ANNS.ChapterII.SheafModules.CompactMV.Intrinsic
