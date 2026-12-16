module

public import ANNS.ChapterII.LocalizationSupported

/-! # ANNS II.3.71–72. The supported class of the differential of an arbitrary lift, with positive sign. -/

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
    (W : Opens X) {F : SheafOfModules.{u} R} {U V : Opens X}

open HomologicalComplex ResolutionCycles
open OpenDerived (evaluate intrinsic restrictGlobal asComplex out outGlobal global_out
  localIso coeffResolution)
open MayerVietoris (underlying)
open LocalSequence (off supportGroups)
open DerivedSquare (classIso)
attribute [local instance] ANNS.ChapterII.sections_additive lemma_3_69
open ResolutionSign
open OpenDerived (Computes localModel onMap model model_lift)
open CompactMV (lift lift_exists)
open CompactMV.Intrinsic.Elements (classOf)

variable {K L : CochainComplex (SheafOfModules.{u} R) ℕ} {a : F ⟶ K.X 0}
    (k : CompactMV.FineResolution R a) (hw : Computes R k W)

variable {T : Supports X} (i : (off W).sets ⊆ T.sets)
    (h : IsAcyclicResolution (gamma R T) K a)

theorem boundary_lift (q : ℕ) (c : (asComplex R W K).X q)
    (hc : (asComplex R W K).d q (q+1) c = 0)
    (b : (applied (Γ R) K).X q) (hb : (restriction R W K).f q b = c)
    (z : (supportedComplex R (off W) K).X (q+1))
    (hz : (supportedComplex R (off W) K).d (q+1) (q+2) z = 0)
    (hd : (inclusion R W K).f (q+1) z = (applied (Γ R) K).d q (q+1) b) :
    (canonical (gamma R T) h (q+1)).hom
      ((enlargeH R i (q+1)).app F (boundary R W F q
        ((localModel R k W hw q).inv (classOf _ q c hc)))) =
      homologyMap (includeMap R i K) (q+1) (classOf _ (q+1) z hz) := by
  apply at_larger R k i h
  exact (ConcreteCategory.congr_hom (into_injective R W k hw q) (classOf _ q c hc)).trans
    (δ_on_class (rowMap R W (lift R k)) (row_exact R W _
      (LocalSequence.exact_on_injectives R W F)) q c hc b hb z hz hd)

theorem derivative_supported (q : ℕ) (b : (applied (Γ R) K).X q)
    (hc : (asComplex R W K).d q (q+1) ((restriction R W K).f q b) = 0) :
    (applied (Γ R) K).d q (q+1) b ∈ supported R (off W) (K.X (q+1)) := by
  apply (LocalSequence.off_iff R W _ _).mpr
  exact (ConcreteCategory.congr_hom (restriction R W K |>.comm q (q+1)).symm b).trans hc

theorem boundary_section (q : ℕ) (c : (asComplex R W K).X q)
    (hc : (asComplex R W K).d q (q+1) c = 0)
    (b : (applied (Γ R) K).X q) (hb : (restriction R W K).f q b = c)
    (z : (supportedComplex R T K).X (q+1))
    (hz : (supportedComplex R T K).d (q+1) (q+2) z = 0)
    (hd : z.val = (applied (Γ R) K).d q (q+1) b) :
    (canonical (gamma R T) h (q+1)).hom
      ((enlargeH R i (q+1)).app F (boundary R W F q
        ((localModel R k W hw q).inv (classOf _ q c hc)))) =
      classOf _ (q+1) z hz := by
  let y : (supportedComplex R (off W) K).X (q+1) :=
    ⟨(applied (Γ R) K).d q (q+1) b,derivative_supported R W q b (by rw [hb,hc])⟩
  have hy : (supportedComplex R (off W) K).d (q+1) (q+2) y = 0 := by
    apply Subtype.ext
    exact ConcreteCategory.congr_hom ((applied (Γ R) K).d_comp_d q (q+1) (q+2)) b
  rw [boundary_lift R W k hw i h q c hc b hb y hy rfl]
  unfold classOf
  apply ModuleHomologyRepresentatives.homologyMap_cyclesMk
  exact Subtype.ext hd.symm

end ANNS.ChapterII.SheafModules.Localization
