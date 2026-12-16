module

public import ANNS.ChapterII.IntrinsicFineBoundary

/-! # ANNS II.3.74. A short exact sequence of intrinsic compact-section complexes. -/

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

open MayerVietoris (signed signed_map resolution_flabby)
open ResolutionCycles ResolutionSign
attribute [local instance] lemma_3_69
variable {F : SheafOfModules.{u} R} {U V T : Opens X}
    {K L : CochainComplex (SheafOfModules.{u} R) ℕ} {a : F ⟶ K.X 0}

def wholeSections :
    gamma R (withinOpen ⊤) ≅ gamma R (Supports.compact X) where
  hom := enlargeSupport R top_sets
  inv := enlargeSupport R sets_top
  hom_inv_id := rfl
  inv_hom_id := rfl

def wholeComplexIso (K : CochainComplex (SheafOfModules.{u} R) ℕ) :
    supportedModule R K ⊤ ≅ applied (gamma R (Supports.compact X)) K :=
  (NatIso.mapHomologicalComplex (wholeSections R) _).app K

theorem extend_commute (K : CochainComplex (SheafOfModules.{u} R) ℕ) (i : U ≤ V) :
    localExtension R K i ≫ wholeExtension R K V = wholeExtension R K U := by
  apply HomologicalComplex.hom_ext
  intro q
  exact congrArg (fun f ↦ NatTrans.app f (K.X q)) (extendSections_top R i)

def localRow (K : CochainComplex (SheafOfModules.{u} R) ℕ) (U V : Opens X) :=
  signed (localExtension R K (inf_le_left : U ⊓ V ≤ U))
    (localExtension R K (inf_le_right : U ⊓ V ≤ V))
    (wholeExtension R K U) (wholeExtension R K V)
    ((extend_commute R K _).trans (extend_commute R K _).symm)

theorem module_commute (K : CochainComplex (SheafOfModules.{u} R) ℕ) (U : Opens X) :
    (complexes R U K).hom ≫ wholeExtension R K U =
      moduleMap R K (le_top : U ≤ ⊤) ≫ (wholeComplexIso R K).hom :=
  complexes_whole R U K

def localRowIso (K : CochainComplex (SheafOfModules.{u} R) ℕ) (U V : Opens X) :
    moduleRow R K U V ≅ localRow R K U V := by
  refine ShortComplex.isoMk (complexes R (U ⊓ V) K)
    (biprod.mapIso (complexes R U K) (complexes R V K)) (wholeComplexIso R K) ?_ ?_
  · apply biprod.hom_ext <;> simp [moduleRow,localRow,signed,complexes_extend]
  · apply biprod.hom_ext' <;> simp [moduleRow,localRow,signed,module_commute]

theorem local_short (h : U ⊔ V = ⊤) (hf : ∀ i, IsFine R (K.X i)) :
    (localRow R K U V).ShortExact :=
  ShortComplex.shortExact_of_iso (localRowIso R K U V)
    (module_short R K (fine_shortExact R K h hf))

end ANNS.ChapterII.SheafModules.CompactMV.Intrinsic
