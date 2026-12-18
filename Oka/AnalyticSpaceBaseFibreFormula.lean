module

public import Oka.AnalyticSpaceBasePlain
public import Oka.AnalyticSpaceValues
public import Oka.AnalyticSpaceSteinFibre
public import Oka.FibreStalkLinear
public import Oka.SquareFlatModule
public import Oka.BaseTensorProduct

/-! Ordinary direct image and the semilinear maps on the individual stalks of a Cartesian square. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan BaseSquare TraceChange ComplexStalk StalkModule


namespace BaseChange
variable {W X Y Z : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable (sq : IsPullback j g f k)
variable {M : SheafOfModules.{0} X.R}
variable {N : SheafOfModules.{0} W.R} (v : M ⟶ push j.lift.σ N)

theorem plain_fibre (p : Z) (z : Fiber g.base p) (x : G Y.scalars (push f.lift.σ M) (k.base p)) :
    FibreStalk.toFibre g.lift.σ Z.scalars W.scalars N (RingHom.ext g.constants) p
      (Ringed.stalkMap k.lift.σ Y.scalars Z.scalars p (plain (commutes sq.w) v) x) z =
    pointMap f.lift g.lift k.lift (commutes sq.w) v X.scalars W.scalars p z
      (FibreStalk.toFibre f.lift.σ Y.scalars X.scalars M (RingHom.ext f.constants)
        (k.base p) x (BaseSquare.onFibre (commutes sq.w) p z)) := by
  obtain ⟨U,_,h,s,rfl⟩ := repr x (show k.base p ∈ (⊤ : Opens Y) from trivial)
  rw [Ringed.on_germ,FibreStalk.germ_formula,FibreStalk.germ_formula,
    BaseSquare.point_formula,Ringed.on_germ]
  exact at_res W.scalars (inc (commutes sq.w) U)
    (Fibres.atFibre (show p ∈ pre k.base U from h) z).property
    (upstairs j.lift.σ N (pre f.base U) (action v _ (upstairs f.lift.σ M U s)))
end BaseChange
end Oka.Grauert.AnalyticSpace
