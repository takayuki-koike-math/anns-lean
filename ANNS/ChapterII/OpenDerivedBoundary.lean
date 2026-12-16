module

public import ANNS.ChapterII.OpenDerivedRow

/-! # ANNS II.3.61, II.3.67. Linearity of the derived Mayer–Vietoris boundary. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.SheafModules.OpenDerived

universe u

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    (W : Opens X)

open CompactMV.Intrinsic (onOpen onRing ambient_top ambient onOpen_flabby)
open MayerVietoris (underlying res)
open HomologicalComplex ResolutionCycles ResolutionSign
attribute [local instance] ANNS.ChapterII.sections_additive
variable (F : SheafOfModules.{u} R) {U V T : Opens X}

open MayerVietoris (mv signed signed_map resolution_flabby mv_shortExact)
open DerivedSquare (classIso)
variable (K : CochainComplex (SheafOfModules.{u} R) ℕ)

abbrev coeffResolution (I : InjectiveResolution F) (W : Opens X) (q : ℕ) :
    (H R W q).obj F ≅ (asComplex R W I.cocomplex).homology q :=
  I.isoRightDerivedObj (evaluate R W) q

def boundary (h : U ⊔ V = ⊤) (q : ℕ) :
    (H R (U ⊓ V) q).obj F ⟶ (H R ⊤ (q+1)).obj F :=
  let I := injectiveResolution F
  (coeffResolution R F I (U ⊓ V) q).hom ≫
    (module_short R I.cocomplex (mv_shortExact R I.cocomplex h (resolution_flabby R I))).δ
      q (q+1) rfl ≫
    (coeffResolution R F I ⊤ (q+1)).inv

theorem boundary_compare (h : U ⊔ V = ⊤) (q : ℕ) :
    (underlying R ⊤).map (boundary R F h q) ≫ (additive R ⊤ (q+1)).hom.app F =
      (additive R (U ⊓ V) q).hom.app F ≫ MayerVietoris.boundary R F h q := by
  let I := injectiveResolution F
  let P := underlying R ⊤
  let a := coeffResolution R F I (U ⊓ V) q
  let b := coeffResolution R F I ⊤ (q+1)
  let e := mv_shortExact R I.cocomplex h (resolution_flabby R I)
  let x := classIso P (asComplex R (U ⊓ V) I.cocomplex) q
  let y := classIso P (asComplex R ⊤ I.cocomplex) (q+1)
  let δ := (module_short R I.cocomplex e).δ q (q+1) rfl
  have he : e.δ q (q+1) rfl ≫ y.hom = x.hom ≫ P.map δ :=
    forget_module_δ R I.cocomplex e q
  rw [← cancel_mono (MayerVietoris.comparison R (injectiveResolution F) ⊤ (q+1)).hom,
    Category.assoc,forget_compare,Category.assoc ((additive R _ _).hom.app F),
    MayerVietoris.compareBoundary,← Category.assoc ((additive R _ _).hom.app F),forget_compare]
  change P.map (a.hom ≫ δ ≫ b.inv) ≫ P.map b.hom ≫ y.inv =
      (P.map a.hom ≫ x.inv) ≫ e.δ q (q+1) rfl
  rw [← cancel_mono y.hom,Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id,
    ← P.map_comp,Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id,
    Category.assoc,he,Category.assoc,Iso.inv_hom_id_assoc,P.map_comp]

def connecting (h : U ⊔ V = ⊤) (q : ℕ) :
    (intrinsic R (U ⊓ V) q).obj F ⟶ (sheafCohomology X R ⊤ (q+1)).obj F :=
  (localIso R (U ⊓ V) q).inv.app F ≫ boundary R F h q ≫ (globalIso R (q+1)).hom.app F

end ANNS.ChapterII.SheafModules.OpenDerived
