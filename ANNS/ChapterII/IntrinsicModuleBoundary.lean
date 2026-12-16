module

public import ANNS.ChapterII.IntrinsicModuleRow

/-! # ANNS II.3.74. The connecting map is linear over the full ambient ring of sections. -/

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

open MayerVietoris (signed signed_map resolution_flabby)
open ResolutionCycles
variable (K : CochainComplex (SheafOfModules.{u} R) ℕ)

variable [LocallyCompactSpace X] (h : U ⊔ V = ⊤)

def ambientBoundary (h : U ⊔ V = ⊤) (q : ℕ) :
    (cohomologyWithSupports R (withinOpen ⊤) q).obj F ⟶
      (cohomologyWithSupports R (withinOpen (U ⊓ V)) (q+1)).obj F :=
  let I := injectiveResolution F
  (supports_resolution R (withinOpen ⊤) I q).hom ≫
    (module_short R I.cocomplex
      (mv_shortExact R I.cocomplex h (resolution_flabby R I))).δ q (q+1) rfl ≫
    (supports_resolution R (withinOpen (U ⊓ V)) I (q+1)).inv

def moduleConnecting (h : U ⊔ V = ⊤) (q : ℕ) :
    (compactCohomology R q).obj F ⟶ (localModules R (U ⊓ V) (q+1)).obj F :=
  (wholeModules R q).inv.app F ≫ ambientBoundary R F h q ≫
    (modules R (U ⊓ V) (q+1)).hom.app F

theorem boundary_eq (q : ℕ) :
    boundary R F h q = (underlying R ⊤).map (ambientBoundary R F h q) := by
  let I := injectiveResolution F
  let P := underlying R ⊤
  let e := mv_shortExact R I.cocomplex h (resolution_flabby R I)
  let a := (supports_resolution R (withinOpen ⊤) I q).hom
  let b := (supports_resolution R (withinOpen (U ⊓ V)) I (q+1)).inv
  let x := DerivedSquare.classIso P (supportedModule R I.cocomplex ⊤) q
  let y := DerivedSquare.classIso P (supportedModule R I.cocomplex (U ⊓ V)) (q+1)
  change (P.map a ≫ x.inv) ≫ e.δ q (q+1) rfl ≫ (y.hom ≫ P.map b) =
    P.map (a ≫ (module_short R I.cocomplex e).δ q (q+1) rfl ≫ b)
  have he : e.δ q (q+1) rfl ≫ y.hom =
      x.hom ≫ P.map ((module_short R I.cocomplex e).δ q (q+1) rfl) :=
    forget_module_δ R I.cocomplex e q
  rw [← Category.assoc _ y.hom,he,Category.assoc,Category.assoc x.hom,
    Iso.inv_hom_id_assoc,P.map_comp,P.map_comp]

theorem connecting_linear (q : ℕ) :
    connecting R F h q = (underlying R ⊤).map (moduleConnecting R F h q) := by
  rw [connecting,moduleConnecting,CategoryTheory.Functor.map_comp,
    CategoryTheory.Functor.map_comp,boundary_eq]
  rfl

theorem moduleConnecting_natural {F G : SheafOfModules.{u} R} (f : F ⟶ G) (q : ℕ) :
    moduleConnecting R F h q ≫ (localModules R (U ⊓ V) (q+1)).map f =
      (compactCohomology R q).map f ≫ moduleConnecting R G h q := by
  have e := connecting_natural R f h q
  rw [connecting_linear,connecting_linear] at e
  apply (underlying R ⊤).map_injective
  rw [CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_comp]
  exact e

end ANNS.ChapterII.SheafModules.CompactMV.Intrinsic
