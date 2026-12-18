module

public import Oka.AnalyticSpaceKunnethProduct
public import Oka.AnalyticSpacePointTensor
public import Oka.AnalyticSpacePointDiagonal

/-! Künneth for actual complex sheaf cohomology of analytic products, with coherent coefficients and compact support on just the first factor. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan ComplexStalk StalkModule BaseChange LeraySplitting Cohomology


namespace Kunneth
variable {W X Z : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} (sq : IsProduct j g)
variable {M : SheafOfModules.{0} X.R} {N : SheafOfModules.{0} Z.R}
variable (h : IsCompact (moduleSupport M)) (m : Coherent X.R M) (n : Coherent Z.R N)

open TensorProduct

def component (M : SheafOfModules.{0} X.R) (N : SheafOfModules.{0} Z.R) (p q : ℕ) :
    G pt.scalars (terms (toPoint X) (toPoint Z) M N p q) star ≃ₗ[ℂ]
      ↥(H X M q) ⊗[ℂ] ↥(H Z N p) :=
  (PointModule.tensor _ _ star).symm.trans
    (TensorProduct.congr (Cohomology.point (toPoint X) M q star)
      (Cohomology.point (toPoint Z) N p star))

include h m n in
def cohomology (r : ℕ) :
    ↥(H W (exterior j g M N) r) ≃ₗ[ℂ]
      ((i : Fin (r+1)) → ↥(H X M i.val) ⊗[ℂ] ↥(H Z N (r-i.val))) :=
  (Cohomology.point (g ≫ toPoint Z) (exterior j g M N) r star).symm.trans
    ((FibreStalk.via pt.scalars star (product sq h m n r)).trans
      ((PointModule.components star (terms (toPoint X) (toPoint Z) M N) r).trans
        (LinearEquiv.piCongrRight fun i => component M N (r-i.val) i.val)))

abbrev box (M : SheafOfModules.{0} X.R) (N : SheafOfModules.{0} Z.R) :=
  exterior (ProductPatch.left X Z) (ProductPatch.right X Z) M N

include h m n in
def formula (r : ℕ) :
    ↥(H (ProductPatch.space X Z) (box M N) r) ≃ₗ[ℂ]
      ((i : Fin (r+1)) → ↥(H X M i.val) ⊗[ℂ] ↥(H Z N (r-i.val))) :=
  cohomology (ProductPatch.product X Z) h m n r
end Kunneth
end Oka.Grauert.AnalyticSpace
