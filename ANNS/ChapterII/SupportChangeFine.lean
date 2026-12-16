module

public import ANNS.ChapterII.ResolutionSignInjective
public import ANNS.ChapterII.CompactMVFineComparison

/-! # ANNS II.3.68–73. The fine-resolution comparison agrees with the sign-normalized derived comparison. -/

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
attribute [local instance] lemma_3_69
open HomologicalComplex
open MayerVietoris (underlying)
namespace CompactMV

variable [T2Space X] [LocallyCompactSpace X] [ParacompactSpace X] {F : SheafOfModules.{u} R}
    {K : CochainComplex (SheafOfModules.{u} R) ℕ} {a : F ⟶ K.X 0}
    (h : FineResolution R a)

include h in
theorem acyclic_on (U : Opens X) : IsAcyclicResolution (gamma R (withinOpen U)) K a :=
  ⟨h.mono,h.first,h.exact,fun i ↦ proposition_3_70_fine R _ (enlarges U) (h.fine i)⟩

include h in
def canonicalOn (U : Opens X) (n : ℕ) :
    (groups R U n).obj F ≅ H R K U n :=
  (underlying R ⊤).mapIso (ResolutionSign.canonical _ (acyclic_on R h U) n) ≪≫
    (((((gamma R (withinOpen U)).mapHomologicalComplex _).obj K).sc n).mapHomologyIso
      (underlying R ⊤)).symm

theorem canonicalOn_lift (U : Opens X) (n : ℕ) :
    (canonicalOn R h U n).hom ≫ Hmap R (lift R h) U n =
      (comparison R (injectiveResolution F) U n).hom := by
  let I := injectiveResolution F
  let T := gamma R (withinOpen U)
  let D := underlying R ⊤
  let ψ := (T.mapHomologicalComplex _).map (lift R h)
  have he := ShortComplex.mapHomologyIso_inv_naturality
    ((shortComplexFunctor _ _ n).map ψ) D
  have hn := congrArg D.map (ResolutionSign.canonical_lift T (acyclic_on R h U) I
    (lift R h) (lift_exists R h).choose_spec n)
  rw [D.map_comp] at hn
  unfold canonicalOn comparison LocalSequence.compare
  simp only [Iso.trans_hom,CategoryTheory.Functor.mapIso_hom,Iso.symm_hom]
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun k ↦ D.map (ResolutionSign.canonical T (acyclic_on R h U) n).hom ≫ k)
      he.symm).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (fun k ↦ k ≫ (((LocalSequence.asModule R (withinOpen U) I).sc n).mapHomologyIso D).inv)
          hn)))

theorem canonicalOn_fine (U : Opens X) (n : ℕ) :
    (canonicalOn R h U n).hom ≫ (fineIso R h U n).hom = 𝟙 _ := by
  simp only [fineIso,Iso.trans_hom,asIso_hom,Iso.symm_hom]
  rw [← Category.assoc,canonicalOn_lift,Iso.hom_inv_id]

end CompactMV

end ANNS.ChapterII.SheafModules
