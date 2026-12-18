module

public import Oka.AnalyticSpaceKunnethRelative
public import Oka.AnalyticSpacePointFree
public import Oka.AnalyticSpaceCohomologyPoint

/-! The direct images of an external product over the analytic point split if only the first factor has compact support. -/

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

include h m

theorem commutes (f : X ⟶ pt) (q : ℕ) : CommutesUniversally f M q :=
  fun _ k => flat_comparison f k (properSupport_of_compact f.base h) m (point_flat k) q

include n

def second (q : ℕ) :
    Tensor.obj ((pull (toPoint Z)).obj ((image (toPoint X) q).obj M)) N ≅
      (image g q).obj (exterior j g M N) :=
  crossIso sq (properSupport_of_compact _ h) m n q (commutes h m _ q)

include sq in
theorem representatives : HasLifts g (exterior j g M N) :=
  lifts sq (properSupport_of_compact _ h) m n (PointModule.lifts _ _)
    (fun q => commutes h m _ (q+1))

def product (r : ℕ) :
    (image (g ≫ toPoint Z) r).obj (exterior j g M N) ≅
      diagonal (terms (toPoint X) (toPoint Z) M N) r :=
  relative sq (properSupport_of_compact _ h) m n (PointModule.lifts _ _)
    (commutes h m _) (fun p q => PointModule.projection _ _ p
      (on_support (toPoint X) (properSupport_of_compact _ h) m q).1) r
end Kunneth
end Oka.Grauert.AnalyticSpace
