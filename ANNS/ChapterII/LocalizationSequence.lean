module

public import ANNS.ChapterII.LocalizationBoundary

/-! # ANNS II.3.71–72. The complete localization sequence in modules, using the restricted coefficients on W. -/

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

open CompactMV.Intrinsic (reflect_exact)

theorem discard_out (S : Supports X) (q : ℕ) :
    (underlying R ⊤).map ((discardH R S q).app F) ≫ (outGlobal R q).hom.app F =
      (Iso.refl _).hom ≫ LocalSequence.forgetSupport R F S q := by
  rw [OpenDerived.outGlobal_id]
  exact (Category.comp_id _).trans ((forgetSupport_eq R F S q).symm.trans (Category.id_comp _).symm)

theorem discard_mono (S : Supports X) : Mono ((discardH R S 0).app F) := by
  have he : Mono ((discardH R S 0).app F ≫ (sheafCohomology_zero X R ⊤).hom.app F) := by
    rw [discardH_zero]
    have : Mono ((discardSupport R S).app F) :=
      (ModuleCat.mono_iff_injective _).mpr (fun _ _ e ↦ Subtype.ext e)
    infer_instance
  exact mono_of_mono _ ((sheafCohomology_zero X R ⊤).hom.app F)

theorem proposition_3_71_modules :
    Mono ((discardH R (off W) 0).app F) ∧ ∀ q : ℕ,
    ExactPair ((discardH R (off W) q).app F) ((restrictGlobal R W q).app F) ∧
    ExactPair ((restrictGlobal R W q).app F) (boundary R W F q) ∧
    ExactPair (boundary R W F q) ((discardH R (off W) (q+1)).app F) := by
  refine ⟨discard_mono R F (off W),fun q ↦ ?_⟩
  obtain ⟨ha,hb,hc⟩ := (LocalSequence.proposition_3_71 R W F).2 q
  have he : (underlying R ⊤).map (boundary R W F q) ≫ (Iso.refl _).hom =
      (out R W q).hom.app F ≫ LocalSequence.δ R W F q :=
    (Category.comp_id _).trans (boundary_out R W F q)
  exact ⟨reflect_exact R (ha.transport (Iso.refl _) ((outGlobal R q).app F)
      ((out R W q).app F) (discard_out R F (off W) q) (global_out R W F q)),
    reflect_exact R (hb.transport ((outGlobal R q).app F) ((out R W q).app F)
      (Iso.refl _) (global_out R W F q) he),
    reflect_exact R (hc.transport ((out R W q).app F) (Iso.refl _)
      ((outGlobal R (q+1)).app F) he (discard_out R F (off W) (q+1)))⟩

end ANNS.ChapterII.SheafModules.Localization
