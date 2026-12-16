module

public import ANNS.ChapterII.SupportChangeFunctor
public import ANNS.ChapterII.LocalCohomologySequence
public import ANNS.ChapterII.CompactMVSheaf

/-! # ANNS II.3.68–73. The maps in the two long exact sequences are the same derived inclusions. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.SheafModules

universe u
variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    {S T V : Supports X}

attribute [local instance] ANNS.ChapterII.sections_additive lemma_3_69

open HomologicalComplex
open MayerVietoris (underlying)
variable (F : SheafOfModules.{u} R)

theorem forgetSupport_eq (S : Supports X) (n : ℕ) :
    LocalSequence.forgetSupport R F S n =
    (underlying R ⊤).map ((discardH R S n).app F) := by
  let I := injectiveResolution F
  let T := gamma R S
  let D := underlying R ⊤
  let ψ := DerivedChange.cochain (discardSupport R S) I.cocomplex
  have he := ShortComplex.mapHomologyIso_inv_naturality
    ((shortComplexFunctor _ _ n).map ψ) D
  have hn := congrArg D.map (DerivedChange.compare (discardSupport R S) I n)
  rw [D.map_comp,D.map_comp] at hn
  symm
  rw [← cancel_mono (MayerVietoris.comparison R I ⊤ n).hom]
  rw [LocalSequence.forgetSupport,Category.assoc,Category.assoc,
    Iso.inv_hom_id,Category.comp_id]
  unfold LocalSequence.compare MayerVietoris.comparison
  simp only [Iso.trans_hom,CategoryTheory.Functor.mapIso_hom,Iso.symm_hom]
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun k ↦ k ≫ (((MayerVietoris.asModules R I ⊤).sc n).mapHomologyIso D).inv) hn).trans
      ((Category.assoc _ _ _).trans ((congrArg (fun k ↦ D.map (I.isoRightDerivedObj T n).hom ≫ k)
        he).trans (Category.assoc _ _ _).symm)))

namespace CompactMV
variable [T2Space X] {U W : Opens X}

theorem inclusion_sets (h : U ≤ W) : (withinOpen U).sets ⊆ (withinOpen W).sets :=
  fun _ hs ↦ ⟨hs.1,hs.2.trans h⟩

theorem extendH_eq (i : U ≤ W) (n : ℕ) :
    extendH R F i n = (underlying R ⊤).map ((enlargeH R (inclusion_sets i) n).app F) := by
  let I := injectiveResolution F
  let T := gamma R (withinOpen U)
  let D := underlying R ⊤
  let ψ := DerivedChange.cochain (enlargeSupport R (inclusion_sets i)) I.cocomplex
  have he := ShortComplex.mapHomologyIso_inv_naturality
    ((shortComplexFunctor _ _ n).map ψ) D
  have hn := congrArg D.map (DerivedChange.compare (enlargeSupport R (inclusion_sets i)) I n)
  rw [D.map_comp,D.map_comp] at hn
  symm
  rw [← cancel_mono (comparison R I W n).hom,extendH,Category.assoc,Category.assoc,
    Iso.inv_hom_id,Category.comp_id]
  unfold comparison LocalSequence.compare
  simp only [Iso.trans_hom,CategoryTheory.Functor.mapIso_hom,Iso.symm_hom]
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun k ↦ k ≫ (((LocalSequence.asModule R (withinOpen W) I).sc n).mapHomologyIso D).inv) hn).trans
      ((Category.assoc _ _ _).trans ((congrArg (fun k ↦ D.map (I.isoRightDerivedObj T n).hom ≫ k)
        he).trans (Category.assoc _ _ _).symm)))

theorem extendH_comp {Y : Opens X} (i : U ≤ W) (j : W ≤ Y) (n : ℕ) :
    extendH R F i n ≫ extendH R F j n = extendH R F (i.trans j) n := by
  rw [extendH_eq,extendH_eq,extendH_eq,← CategoryTheory.Functor.map_comp,
    ← NatTrans.comp_app,enlargeH_comp]

theorem extendH_forget (i : U ≤ W) (n : ℕ) :
    extendH R F i n ≫ LocalSequence.forgetSupport R F (withinOpen W) n =
      LocalSequence.forgetSupport R F (withinOpen U) n := by
  rw [extendH_eq,forgetSupport_eq,forgetSupport_eq,← CategoryTheory.Functor.map_comp,
    ← NatTrans.comp_app,enlargeH_discard]

end CompactMV

end ANNS.ChapterII.SheafModules
