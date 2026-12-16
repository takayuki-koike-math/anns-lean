module

public import ANNS.ChapterII.LocalizationSequence

/-! # ANNS II.3.71–72. Change of supports at the level of complexes and cohomology. -/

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

open LocalSequence (compare supportedComplex)
variable {S T : Supports X} (K : CochainComplex (SheafOfModules.{u} R) ℕ)

abbrev change (i : S.sets ⊆ T.sets) :
    supportedComplex R S K ⟶ supportedComplex R T K :=
  ((underlying R ⊤).mapHomologicalComplex _).map (DerivedChange.cochain (enlargeSupport R i) K)

theorem change_compare (i : S.sets ⊆ T.sets) (I : InjectiveResolution F) (n : ℕ) :
    (underlying R ⊤).map ((enlargeH R i n).app F) ≫ (compare R T I n).hom =
      (compare R S I n).hom ≫ homologyMap (change R I.cocomplex i) n := by
  let D := underlying R ⊤
  let ψ := DerivedChange.cochain (enlargeSupport R i) I.cocomplex
  have he := ShortComplex.mapHomologyIso_inv_naturality
    ((shortComplexFunctor _ _ n).map ψ) D
  have hn := congrArg D.map (DerivedChange.compare (enlargeSupport R i) I n)
  rw [D.map_comp,D.map_comp] at hn
  unfold LocalSequence.compare
  simp only [Iso.trans_hom,CategoryTheory.Functor.mapIso_hom,Iso.symm_hom]
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun k ↦ k ≫ (((LocalSequence.asModule R T I).sc n).mapHomologyIso D).inv) hn).trans
      ((Category.assoc _ _ _).trans ((congrArg (fun k ↦ D.map (I.isoRightDerivedObj (gamma R S) n).hom ≫ k)
        he).trans (Category.assoc _ _ _).symm)))

theorem off_subset (i : V ≤ U) : (off U).sets ⊆ (off V).sets :=
  fun _ hk ↦ ⟨hk.1,hk.2.trans (Set.compl_subset_compl.mpr i)⟩

def shrink (i : V ≤ U) : LocalSequence.seq R U K ⟶ LocalSequence.seq R V K where
  τ₁ := change R K (off_subset i)
  τ₂ := 𝟙 _
  τ₃ := MayerVietoris.restrictComplex R K i
  comm₁₂ := by rw [Category.comp_id]; rfl
  comm₂₃ := by
    rw [Category.id_comp]
    ext n : 1
    exact (MayerVietoris.restriction_comp R (K.X n) (le_top : U ≤ ⊤) i).symm

end ANNS.ChapterII.SheafModules.Localization
