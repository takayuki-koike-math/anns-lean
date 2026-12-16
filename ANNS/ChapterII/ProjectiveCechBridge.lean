module

public import ANNS.ChapterII.ProjectiveCechTower

/-! # ANNS II.3.119, equation (90). Identifying the cohomology towers -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII

universe u

open scoped Simplicial
open _root_.AlgebraicTopology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace OrderedCech

variable {X : TopCat.{u}} {ι κ τ : Type u}

namespace Comparison

open HomologicalComplex CategoryTheory.Abelian
attribute [local instance] has_ext
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000

namespace Towers


variable (U : ι → Opens X) (D : ℕᵒᵖ ⥤ AbSheaf X)

abbrev atStage (i : ℕᵒᵖ) : objects.{u} ⥤ AddCommGrpCat.{u} :=
  (CategoryTheory.evaluation _ _).obj i

/-- Stages of a tower preserve the kernel and cokernel defining cohomology. -/
def stageIso (n : ℕ) (i : ℕᵒᵖ) :
    ((towerComplex U D).homology n).obj i ≅ (classes U n).obj (D.obj i) :=
  (((towerComplex U D).sc n).mapHomologyIso (atStage i)).symm ≪≫
    ((complex (D.obj i).obj U).sc n).mapHomologyIso forgetZ

theorem stage_natural (S : ShortComplex objects.{u}) {i j : ℕᵒᵖ} (f : i ⟶ j) :
    S.homology.map f ≫ (S.mapHomologyIso (atStage j)).inv =
      (S.mapHomologyIso (atStage i)).inv ≫
        ShortComplex.homologyMap (S.mapNatTrans ((CategoryTheory.evaluation _ _).map f)) := by
  rw [ShortComplex.homologyMap_mapNatTrans]
  exact (Iso.inv_hom_id_assoc (S.mapHomologyIso (atStage i)) _).symm

/-- The cohomology tower in (88) is naturally the Čech tower in (90).
Naturality here is essential both for applying the derived inverse limit
and for transporting the Mittag-Leffler condition (B). -/
def towerClassesIso (n : ℕ) :
    (towerComplex U D).homology n ≅ D ⋙ classes U n :=
  NatIso.ofComponents (stageIso U D n) (by
    intro i j f
    dsimp only [stageIso, Iso.trans_hom, Iso.symm_hom]
    rw [← Category.assoc]
    erw [stage_natural ((towerComplex U D).sc n) f]
    rw [Category.assoc, Category.assoc]
    refine congrArg ((((towerComplex U D).sc n).mapHomologyIso (atStage i)).inv ≫ ·) ?_
    exact ShortComplex.mapHomologyIso_hom_naturality
      ((shortComplexFunctor _ _ n).map (coeffMap U (D.map f))) forgetZ)

end Towers

end Comparison

end OrderedCech

end ANNS.ChapterII
