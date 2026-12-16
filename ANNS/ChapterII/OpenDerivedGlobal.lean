module

public import ANNS.ChapterII.OpenDerivedRepresentative

/-! # ANNS II.3.61, II.3.67. The cohomology model on X agrees with the canonical global one. -/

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
variable {F : SheafOfModules.{u} R} {U V T : Opens X}

    {K L : CochainComplex (SheafOfModules.{u} R) ℕ} {a : F ⟶ K.X 0}
    (k : CompactMV.FineResolution R a)
open CompactMV (lift lift_exists)
open MayerVietoris (mv signed signed_map resolution_flabby mv_shortExact fine_shortExact)
open DerivedSquare (classIso cycleIso)
open CompactMV.Intrinsic.Elements (classOf)

theorem whole_canonical (ht : Computes R k ⊤)
    (h : IsAcyclicResolution (SheafOfModules.evaluation R (op ⊤)) K a) (q : ℕ) :
    (wholeModel R k ht q).hom ≫
      (classIso (globalScalars R ⊤) (applied (SheafOfModules.evaluation R (op ⊤)) K) q).hom =
    (ModuleCat.restrictScalarsId' _ (globalScalars_id R)).inv.app _ ≫
      (globalScalars R ⊤).map
        (canonical (SheafOfModules.evaluation R (op ⊤)) h q).hom := by
  let P := globalScalars R ⊤
  let B := SheafOfModules.evaluation R (op ⊤)
  have e : (ambientIso R ⊤ q).hom.app F ≫ P.map (canonical B h q).hom =
      (canonical (evaluate R ⊤) (DerivedSquare.after_resolution B P h) q).hom ≫
        (classIso P (applied B K) q).hom :=
    DerivedSquare.after_canonical B P h q
  rw [wholeModel,Iso.trans_hom,Iso.symm_hom,Iso.app_inv,
    model_canonical R ⊤ k ht (DerivedSquare.after_resolution B P h),Category.assoc,← e]
  simp only [globalIso,Iso.trans_inv,NatTrans.comp_app,CategoryTheory.Functor.rightUnitor_inv_app,
    CategoryTheory.Functor.isoWhiskerLeft_inv,Category.id_comp,
    Category.assoc,Iso.inv_hom_id_app_assoc]
  rfl

theorem restrict_class {Λ Λ' : Type u} [Ring Λ] [Ring Λ'] (f : Λ →+* Λ')
    (Z : CochainComplex (ModuleCat.{u} Λ') ℕ) (q : ℕ) (z : Z.X q) (hz : Z.d q (q+1) z = 0) :
    (classIso (ModuleCat.restrictScalars.{u} f) Z q).hom
      (classOf (applied (ModuleCat.restrictScalars.{u} f) Z) q z hz) = classOf Z q z hz := by
  let P := ModuleCat.restrictScalars.{u} f
  let T := applied P Z
  let y := T.cyclesMk (i := q) z (q+1) (by simp) hz
  have hy : (cycleIso P Z q).hom y = Z.cyclesMk (i := q) z (q+1) (by simp) hz := by
    apply (ModuleCat.mono_iff_injective (P.map (Z.iCycles q))).mp inferInstance
    rw [← ConcreteCategory.comp_apply,DerivedSquare.cycles_i]
    exact (T.i_cyclesMk _ _ _ _).trans (Z.i_cyclesMk _ _ _ _).symm
  change (classIso P Z q).hom (T.homologyπ q y) = _
  rw [← ConcreteCategory.comp_apply,DerivedSquare.cycles_π,ConcreteCategory.comp_apply,hy]
  rfl

theorem whole_class (ht : Computes R k ⊤)
    (h : IsAcyclicResolution (SheafOfModules.evaluation R (op ⊤)) K a) (q : ℕ)
    (z : (asComplex R ⊤ K).X q) (hz : (asComplex R ⊤ K).d q (q+1) z = 0) :
    (canonical (SheafOfModules.evaluation R (op ⊤)) h q).hom
      ((wholeModel R k ht q).inv (classOf (asComplex R ⊤ K) q z hz)) =
    classOf (applied (SheafOfModules.evaluation R (op ⊤)) K) q z hz := by
  let B := SheafOfModules.evaluation R (op ⊤)
  let y := classOf (asComplex R ⊤ K) q z hz
  have he := ConcreteCategory.congr_hom (whole_canonical R k ht h q) ((wholeModel R k ht q).inv y)
  rw [ConcreteCategory.comp_apply,← ConcreteCategory.comp_apply (wholeModel R k ht q).inv,
    Iso.inv_hom_id] at he
  exact he.symm.trans (restrict_class _ (applied B K) q z hz)

end ANNS.ChapterII.SheafModules.OpenDerived
