module

public import ANNS.ChapterII.ProjectiveCechBridge

/-! # ANNS II.3.119, equation (90). Compatibility of the canonical projections -/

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

/-- The projection of the complex of inverse limits to a fixed stage. -/
def stageProjection (K : CochainComplex objects.{u} ℕ) (i : ℕᵒᵖ) :
    (inverseLimit.mapHomologicalComplex _).obj K ⟶
      ((atStage i).mapHomologicalComplex _).obj K :=
  ((lim.π i).mapHomologicalComplex _).app K

theorem projection_commutes (i : ℕᵒᵖ) :
    (towerLimitIso U D).hom ≫ stageProjection (towerComplex U D) i =
      (cechAb U).map (limit.π D i) := by
  ext n : 1
  exact preservesLimitIso_hom_π (cochains U n) D i

theorem stage_comparison (n : ℕ) (i : ℕᵒᵖ) :
    homologyMap (stageProjection (towerComplex U D) i) n ≫
      (((towerComplex U D).sc n).mapHomologyIso (atStage i)).hom ≫
        (stageIso U D n i).hom =
      (towerMiddleIso U D n).hom ≫ (classes U n).map (limit.π D i) := by
  let e := towerLimitIso U D
  have h : stageProjection (towerComplex U D) i =
      e.inv ≫ (cechAb U).map (limit.π D i) := by
    rw [← projection_commutes U D i]
    exact (e.inv_hom_id_assoc _).symm
  rw [h, homologyMap_comp]
  dsimp only [stageIso, towerMiddleIso, Iso.trans_hom, Iso.symm_hom]
  rw [Iso.hom_inv_id_assoc, Category.assoc, Category.assoc]
  refine congrArg (homologyMap e.inv n ≫ ·) ?_
  exact ShortComplex.mapHomologyIso_hom_naturality
    ((shortComplexFunctor _ _ n).map (coeffMap U (limit.π D i))) forgetZ

/-- The map from (88) to the limit of stage cohomologies transports to the
canonical Čech comparison, provided it has the defining projection formula. -/
theorem comparison_transport (n : ℕ)
    (g : ((inverseLimit.mapHomologicalComplex _).obj (towerComplex U D)).homology n ⟶
      inverseLimit.obj ((towerComplex U D).homology n))
    (hg : ∀ i : ℕᵒᵖ, g ≫ limit.π ((towerComplex U D).homology n) i =
      homologyMap (stageProjection (towerComplex U D) i) n ≫
        (((towerComplex U D).sc n).mapHomologyIso (atStage i)).hom) :
    g ≫ (inverseLimit.mapIso (towerClassesIso U D n)).hom =
      (towerMiddleIso U D n).hom ≫ compare U D n := by
  apply limit.hom_ext
  intro i
  rw [Category.assoc,Category.assoc,compare_proj]
  change g ≫ limMap (towerClassesIso U D n).hom ≫ limit.π _ i = _
  rw [limMap_π, ← Category.assoc, hg, Category.assoc]
  exact stage_comparison U D n i

end Towers

end Comparison

end OrderedCech

end ANNS.ChapterII
