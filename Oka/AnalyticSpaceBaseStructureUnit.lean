module

public import Oka.AnalyticSpaceBasePlain
public import Oka.AnalyticSpaceSteinBase

/-! Structure-sheaf version of the comparison. The adjoint of pullback on functions is the unit-object isomorphism. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan BaseSquare TraceChange ComplexStalk StalkModule


namespace BaseChange
variable {X Y : AnalyticSpace} (f : X ⟶ Y)

theorem unit_adjoint :
    Ringed.adjoint f.lift.σ (Evaluated.unitMap f.lift.σ) = (Ringed.backUnit f.lift.σ).hom := by
  rfl

theorem unit_triangle :
    Ringed.unit f.lift.σ (SheafOfModules.unit Y.R) ≫
      (direct f.lift.σ).map (Ringed.backUnit f.lift.σ).hom = Evaluated.unitMap f.lift.σ := by
  rw [← unit_adjoint,Ringed.triangle]
end BaseChange
end Oka.Grauert.AnalyticSpace
