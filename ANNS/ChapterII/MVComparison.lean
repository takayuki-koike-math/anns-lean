module

public import ANNS.ChapterII.MVNaturality

/-! # ANNS II.3.67. Agreement with the sheaf cohomology of II.3.61 -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace MayerVietoris
open SheafModules

open HomologicalComplex
attribute [local instance] ANNS.ChapterII.sections_additive

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    {F G : SheafOfModules.{u} R} (I : InjectiveResolution F) (J : InjectiveResolution G)

abbrev underlying (U : Opens X) : ModuleCat (R.obj.obj (op U)) ⥤ AddCommGrpCat.{u} :=
  forget₂ _ AddCommGrpCat

abbrev groups (U : Opens X) (n : ℕ) := sheafCohomology X R U n ⋙ underlying R U

abbrev asModules (U : Opens X) :=
  ((SheafOfModules.evaluation R (op U)).mapHomologicalComplex _).obj I.cocomplex

def comparison (U : Opens X) (n : ℕ) :
    (groups R U n).obj F ≅ H R I.cocomplex U n :=
  (underlying R U).mapIso (sheafCohomology_resolution X R U F I n) ≪≫
    (((asModules R I U).sc n).mapHomologyIso (underlying R U)).symm

theorem comparison_natural (f : F ⟶ G) (φ : I.cocomplex ⟶ J.cocomplex)
    (hφ : I.ι.f 0 ≫ φ.f 0 = f ≫ J.ι.f 0) (U : Opens X) (n : ℕ) :
    (groups R U n).map f ≫ (comparison R J U n).hom =
      (comparison R I U n).hom ≫ Hmap R φ U n := by
  let T := SheafOfModules.evaluation R (op U)
  let D := underlying R U
  let ψ := (T.mapHomologicalComplex _).map φ
  have he := ShortComplex.mapHomologyIso_inv_naturality
    ((shortComplexFunctor _ _ n).map ψ) D
  have hn := congrArg D.map (InjectiveResolution.isoRightDerivedObj_hom_naturality f I J φ hφ T n)
  rw [D.map_comp,D.map_comp] at hn
  unfold comparison
  simp only [Iso.trans_hom,CategoryTheory.Functor.mapIso_hom,Iso.symm_hom]
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun k ↦ k ≫ (((asModules R J U).sc n).mapHomologyIso D).inv) hn).trans
      ((Category.assoc _ _ _).trans ((congrArg (fun k ↦ D.map (I.isoRightDerivedObj T n).hom ≫ k)
        he).trans (Category.assoc _ _ _).symm)))

theorem resolution_flabby (n : ℕ) : IsFlabby R (I.cocomplex.X n) := by
  have := I.injective n
  exact injective_isFlabby R _

end MayerVietoris

end ANNS.ChapterII
