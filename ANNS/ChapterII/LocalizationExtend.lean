module

public import ANNS.ChapterII.LocalizationRepresentative

/-! # ANNS II.3.71–72. Extend a representative near infinity using softness. -/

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

open MayerVietoris (res res_germ)
open CompactSequence (outside reverse)
variable [T2Space X] [LocallyCompactSpace X]

theorem extend_near_infinity {M : SheafOfModules.{u} R} (h : IsSoft R M)
    (C : Compacts X) (s : Sec R M (outside C)) :
    ∃ (D : Compacts X) (i : C ⟶ D) (t : Sec R M ⊤),
      res R M (le_top : outside D ≤ ⊤) t = res R M (reverse i) s := by
  obtain ⟨L,hL,hi⟩ := exists_compact_superset C.isCompact
  let D : Compacts X := ⟨L,hL⟩
  let i : C ⟶ D := homOfLE (hi.trans interior_subset)
  obtain ⟨t,ht⟩ := (soft_iff_germs R M).mp h (interior L)ᶜ isOpen_interior.isClosed_compl
    (outside C) (Set.compl_subset_compl.mpr hi) s
  refine ⟨D,i,t,?_⟩
  apply sec_ext R M
  intro x hx
  rw [res_germ R M _ _ hx,res_germ R M _ _ hx]
  exact ht x (fun he ↦ hx (interior_subset he))

include k in
theorem lift_at_infinity (C : Compacts X) (q : ℕ) (c : (asComplex R (outside C) K).X q)
    (hc : (asComplex R (outside C) K).d q (q+1) c = 0) [ParacompactSpace X] :
    ∃ (D : Compacts X) (i : C ⟶ D) (b : (applied (Γ R) K).X q),
      (restriction R (outside D) K).f q b = (OpenDerived.resMap R K (reverse i)).f q c ∧
      (applied (Γ R) K).d q (q+1) b ∈ supported R (off (outside D)) (K.X (q+1)) := by
  obtain ⟨D,i,b,hb⟩ := extend_near_infinity R (fine_soft R (K.X q) (k.fine q)) C c
  refine ⟨D,i,b,hb,derivative_supported R _ q b ?_⟩
  have e : (restriction R (outside D) K).f q b = (OpenDerived.resMap R K (reverse i)).f q c := hb
  rw [e,← ConcreteCategory.comp_apply,HomologicalComplex.Hom.comm,ConcreteCategory.comp_apply,
    hc,map_zero]

theorem germ_onto (M : SheafOfModules.{u} R) (h : IsSoft R M) :
    Epi ((CompactSequence.germ R).app M) := by
  apply (AddCommGrpCat.epi_iff_surjective _).mpr
  intro y
  obtain ⟨C,x,rfl⟩ := Concrete.colimit_exists_rep (CompactSequence.diagram R M) y
  obtain ⟨D,i,b,hb⟩ := extend_near_infinity R (M := M) h C x
  refine ⟨b,?_⟩
  rw [CompactSequence.germ_eq R M D,ConcreteCategory.comp_apply]
  exact (congrArg (colimit.ι (CompactSequence.diagram R M) D) hb).trans
    (ConcreteCategory.congr_hom (colimit.w (CompactSequence.diagram R M) i) x)

end ANNS.ChapterII.SheafModules.Localization
