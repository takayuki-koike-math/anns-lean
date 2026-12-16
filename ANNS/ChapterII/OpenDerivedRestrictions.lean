module

public import ANNS.ChapterII.OpenDerivedAmbient

/-! # ANNS II.3.61, II.3.67. Restriction on the derived functors with global scalars. -/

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

theorem globalScalars_id :
    (R.obj.map (homOfLE (le_top : (⊤ : Opens X) ≤ ⊤)).op).hom = RingHom.id (ringOf R) :=
  congrArg RingCat.Hom.hom (R.obj.map_id (op ⊤))

def globalIso (q : ℕ) : H R ⊤ q ≅ sheafCohomology X R ⊤ q :=
  ambientIso R ⊤ q ≪≫ CategoryTheory.Functor.isoWhiskerLeft (sheafCohomology X R ⊤ q)
    (ModuleCat.restrictScalarsId' _ (globalScalars_id R)) ≪≫ CategoryTheory.Functor.rightUnitor _

def resH (i : V ≤ U) (q : ℕ) : H R U q ⟶ H R V q :=
  NatTrans.rightDerived (restriction R i) q

theorem resH_comp (i : V ≤ U) (j : T ≤ V) (q : ℕ) :
    resH R i q ≫ resH R j q = resH R (j.trans i) q := by
  unfold resH
  rw [← NatTrans.rightDerived_comp,restriction_comp]

theorem resH_id (q : ℕ) : resH R (le_refl W) q = 𝟙 _ := by
  unfold resH
  rw [restriction_id,NatTrans.rightDerived_id]

theorem resH_zero (i : V ≤ U) :
    (resH R i 0).app F ≫ (evaluate R V).rightDerivedZeroIsoSelf.hom.app F =
      (evaluate R U).rightDerivedZeroIsoSelf.hom.app F ≫ (restriction R i).app F :=
  DerivedChange.rightDerived_zero (restriction R i) F

theorem resH_boundary (i : V ≤ U) {S : ShortComplex (SheafOfModules.{u} R)}
    (h : S.ShortExact) (q : ℕ) :
    derivedBoundary (evaluate R U) h q ≫ (resH R i (q+1)).app S.X₁ =
      (resH R i q).app S.X₃ ≫ derivedBoundary (evaluate R V) h q :=
  DerivedChange.derived (restriction R i) S h q

def restrict (i : V ≤ U) (q : ℕ) : intrinsic R U q ⟶ intrinsic R V q :=
  (localIso R U q).inv ≫ resH R i q ≫ (localIso R V q).hom

def restrictGlobal (U : Opens X) (q : ℕ) :
    sheafCohomology X R ⊤ q ⟶ intrinsic R U q :=
  (globalIso R q).inv ≫ resH R le_top q ≫ (localIso R U q).hom

theorem restrict_comp (i : V ≤ U) (j : T ≤ V) (q : ℕ) :
    restrict R i q ≫ restrict R j q = restrict R (j.trans i) q := by
  simp only [restrict,Category.assoc,Iso.hom_inv_id_assoc]
  rw [← Category.assoc (resH R i q),resH_comp]

theorem restrictGlobal_comp (i : V ≤ U) (q : ℕ) :
    restrictGlobal R U q ≫ restrict R i q = restrictGlobal R V q := by
  simp only [restrictGlobal,restrict,Category.assoc,Iso.hom_inv_id_assoc]
  rw [← Category.assoc (resH R _ q),resH_comp]

end ANNS.ChapterII.SheafModules.OpenDerived
