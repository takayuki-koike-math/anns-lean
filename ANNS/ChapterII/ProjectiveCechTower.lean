module

public import ANNS.ChapterII.ProjectiveCechLimit
public import ANNS.ChapterII.TowerDerivedLimit

/-! # ANNS II.3.119, equation (90). The Čech complex in the category of towers -/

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

/-- Reindex the Čech complexes as a single complex of inverse systems.
The term in degree n is definitionally the tower appearing in condition (A). -/
def towerComplex : CochainComplex objects.{u} ℕ where
  X n := D ⋙ cochains U n
  d i j :=
    { app k := ((cechAb U).obj (D.obj k)).d i j
      naturality := fun _ _ f ↦ ((cechAb U).map (D.map f)).comm i j }
  shape := by
    intro i j h
    ext k : 2
    exact ((cechAb U).obj (D.obj k)).shape i j h
  d_comp_d' := by
    intro i j k _ _
    ext l : 2
    exact ((cechAb U).obj (D.obj l)).d_comp_d i j k

/-- The isomorphism in (89) for the termwise limit used in (88). -/
def towerLimitIso :
    (cechAb U).obj (limit D) ≅
      (inverseLimit.mapHomologicalComplex _).obj (towerComplex U D) :=
  HomologicalComplex.Hom.isoOfComponents (termIso U D) (by
    intro i j _
    apply limit.hom_ext
    intro k
    rw [Category.assoc, Category.assoc]
    change (termIso U D i).hom ≫ limMap ((towerComplex U D).d i j) ≫
        limit.π (D ⋙ cochains U j) k =
      ((cechAb U).obj (limit D)).d i j ≫ (termIso U D j).hom ≫
        limit.π (D ⋙ cochains U j) k
    unfold termIso
    erw [limMap_π, ← Category.assoc, preservesLimitIso_hom_π, preservesLimitIso_hom_π]
    exact ((cechAb U).map (limit.π D k)).comm i j)

/-- Comparison of the middle terms of (88) and (90). -/
def towerMiddleIso (n : ℕ) :
    ((inverseLimit.mapHomologicalComplex _).obj (towerComplex U D)).homology n ≅
      (classes U n).obj (limit D) :=
  (homologyFunctor _ _ n).mapIso (towerLimitIso U D).symm ≪≫
    ((complex (limit D).obj U).sc n).mapHomologyIso forgetZ

end Towers

end Comparison

end OrderedCech

end ANNS.ChapterII
