module

public import ANNS.ChapterII.LocalizationRow

/-! # ANNS II.3.71–72. The intrinsic boundary with values over Γ(X,R). -/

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

open OpenDerived (additive forget_compare)

def ambientBoundary (q : ℕ) :
    (OpenDerived.H R W q).obj F ⟶ (cohomologyWithSupports R (off W) (q+1)).obj F :=
  let I := injectiveResolution F
  (coeffResolution R F I W q).hom ≫
    (row_exact R W I.cocomplex (LocalSequence.exact_on_injectives R W F)).δ q (q+1) rfl ≫
      (supports_resolution R (off W) I (q+1)).inv

theorem ambient_compare (q : ℕ) :
    (underlying R ⊤).map (ambientBoundary R W F q) =
      (additive R W q).hom.app F ≫ LocalSequence.δ R W F q := by
  let I := injectiveResolution F
  let P := underlying R ⊤
  let a := coeffResolution R F I W q
  let b := supports_resolution R (off W) I (q+1)
  let e := LocalSequence.exact_on_injectives R W F
  let x := classIso P (asComplex R W I.cocomplex) q
  let y := classIso P (applied (gamma R (off W)) I.cocomplex) (q+1)
  let δ := (row_exact R W I.cocomplex e).δ q (q+1) rfl
  have he : e.δ q (q+1) rfl ≫ y.hom = x.hom ≫ P.map δ := forget_δ R W I.cocomplex e q
  rw [← cancel_mono (LocalSequence.compare R (off W) (injectiveResolution F) (q+1)).hom,
    Category.assoc,LocalSequence.cmp₃,← Category.assoc,forget_compare]
  change P.map (a.hom ≫ δ ≫ b.inv) ≫ P.map b.hom ≫ y.inv =
      (P.map a.hom ≫ x.inv) ≫ e.δ q (q+1) rfl
  rw [← cancel_mono y.hom,Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id,
    ← P.map_comp,Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id,
    Category.assoc,he,Category.assoc,Iso.inv_hom_id_assoc,P.map_comp]

def boundary (q : ℕ) :
    (intrinsic R W q).obj F ⟶ (cohomologyWithSupports R (off W) (q+1)).obj F :=
  (localIso R W q).inv.app F ≫ ambientBoundary R W F q

theorem boundary_out (q : ℕ) :
    (underlying R ⊤).map (boundary R W F q) =
      (out R W q).hom.app F ≫ LocalSequence.δ R W F q := by
  rw [boundary,CategoryTheory.Functor.map_comp,ambient_compare,← Category.assoc]
  rfl

theorem boundary_natural {F G : SheafOfModules.{u} R} (f : F ⟶ G) (q : ℕ) :
    boundary R W F q ≫ (cohomologyWithSupports R (off W) (q+1)).map f =
      (intrinsic R W q).map f ≫ boundary R W G q := by
  let D := underlying R ⊤
  apply D.map_injective
  rw [D.map_comp,D.map_comp,boundary_out,boundary_out,Category.assoc]
  have ht : D.map ((intrinsic R W q).map f) ≫ (out R W q).hom.app G =
      (out R W q).hom.app F ≫ (MayerVietoris.groups R W q).map f :=
    (out R W q).hom.naturality f
  rw [← Category.assoc (D.map ((intrinsic R _ _).map f)),ht,Category.assoc]
  exact congrArg ((out R W q).hom.app F ≫ ·) (LocalSequence.proposition_3_71_natural R W f q)

end ANNS.ChapterII.SheafModules.Localization
