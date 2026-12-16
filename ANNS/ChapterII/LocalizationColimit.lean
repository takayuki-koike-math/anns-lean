module

public import ANNS.ChapterII.LocalizationImage

/-! # ANNS II.3.71–72. The canonical colimit over compact supports, natural in the coefficients. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.SheafModules.Localization

universe u

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    (W : Opens X) (F : SheafOfModules.{u} R) {U V : Opens X}

open HomologicalComplex ResolutionCycles
open OpenDerived (evaluate intrinsic restrictGlobal asComplex out outGlobal global_out
  localIso coeffResolution)
open MayerVietoris (underlying)
open LocalSequence (off supportGroups)
open DerivedSquare (classIso)
attribute [local instance] ANNS.ChapterII.sections_additive lemma_3_69

variable [T2Space X]
open CompactSequence (outside reverse limitGroup cohomologyDiagram)
open OpenDerived (restrict restrict_comp restrictGlobal_comp)

def compactDesc (q : ℕ) : colimit (compactDiagram R F q) ⟶ (compactCohomology R q).obj F :=
  colimit.desc _ (compactCocone R F q)

theorem compactDesc_leg (C : Compacts X) (q : ℕ) :
    colimit.ι (compactDiagram R F q) C ≫ compactDesc R F q = toCompact R F C q :=
  colimit.ι_desc (compactCocone R F q) C

theorem compactDesc_bijective (q : ℕ) : Function.Bijective (compactDesc R F q) := by
  constructor
  · intro a b h
    obtain ⟨C,x,rfl⟩ := Concrete.colimit_exists_rep (compactDiagram R F q) a
    obtain ⟨D,y,rfl⟩ := Concrete.colimit_exists_rep (compactDiagram R F q) b
    rw [← ConcreteCategory.comp_apply,← ConcreteCategory.comp_apply,
      compactDesc_leg,compactDesc_leg] at h
    obtain ⟨L,i,j,hL⟩ := (toCompact_eq R F C D q x y).mp h
    rw [← colimit.w (compactDiagram R F q) i,← colimit.w (compactDiagram R F q) j,
      ConcreteCategory.comp_apply,ConcreteCategory.comp_apply]
    exact congrArg (colimit.ι (compactDiagram R F q) L) hL
  · intro y
    obtain ⟨C,x,rfl⟩ := compact_rep R F q y
    exact ⟨_,ConcreteCategory.congr_hom (compactDesc_leg R F C q) x⟩

def compactIso (q : ℕ) : colimit (compactDiagram R F q) ≅ (compactCohomology R q).obj F :=
  letI : IsIso (compactDesc R F q) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (compactDesc_bijective R F q)
  asIso (compactDesc R F q)

variable {F G : SheafOfModules.{u} R} (f : F ⟶ G)

def compactMap (q : ℕ) : compactDiagram R F q ⟶ compactDiagram R G q where
  app C := (cohomologyWithSupports R (off (outside C)) q).map f
  naturality _ _ i := ((enlargeH R (off_subset (reverse i)) q).naturality f).symm

theorem compactIso_natural (q : ℕ) :
    colim.map (compactMap R f q) ≫ (compactIso R G q).hom =
      (compactIso R F q).hom ≫ (compactCohomology R q).map f := by
  change _ ≫ compactDesc R G q = compactDesc R F q ≫ _
  apply colimit.hom_ext
  intro C
  rw [← Category.assoc,← Category.assoc (colimit.ι _ C),colimit.ι_map,Category.assoc,
    compactDesc_leg,compactDesc_leg]
  exact (enlargeH R (compact_supports C) q).naturality f

end ANNS.ChapterII.SheafModules.Localization
