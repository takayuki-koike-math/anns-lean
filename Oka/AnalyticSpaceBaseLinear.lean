module

public import Oka.AnalyticSpaceBasePoint

/-! The complex-linear stalk map for any coefficient arrow, and surjectivity of the adjunction unit on stalks for scalar quotients. -/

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
variable (k : Z ⟶ Y) (z : Z) {P : SheafOfModules.{0} Y.R} {Q : SheafOfModules.{0} Z.R}

def stalkLinear (v : P ⟶ push k.lift.σ Q) :
    G Y.scalars P (k.base z) →ₗ[ℂ] G Z.scalars Q z where
  toFun := Ringed.stalkMap k.lift.σ Y.scalars Z.scalars z v
  map_add' := by
    let _ := structureAt Y.scalars P (k.base z)
    let _ := structureAt Z.scalars Q z
    exact (Ringed.stalkMap k.lift.σ Y.scalars Z.scalars z v).map_add
  map_smul' a t := by
    change Ringed.stalkMap k.lift.σ Y.scalars Z.scalars z v (a • t) =
      a • Ringed.stalkMap k.lift.σ Y.scalars Z.scalars z v t
    rw [← constant_action Y.scalars P _ a t,Ringed.on_act]
    exact (congrArg (fun s => act s (Ringed.stalkMap k.lift.σ Y.scalars Z.scalars z v t))
      (k.scalar z a)).trans (constant_action Z.scalars Q z a _)

variable (P)

abbrev unitLinear := stalkLinear k z (Ringed.unit k.lift.σ P)

theorem unit_onto (e : Function.Surjective (k.stalkMap z)) :
    Function.Surjective (unitLinear k z P) := by
  let _ := ring Y.T (k.base z)
  let _ := ring Z.T z
  let _ := structureAt Y.scalars P (k.base z)
  let _ := structureAt Z.scalars ((pull k).obj P) z
  exact (ChangeScalars.extend_onto_iff
    (Ringed.stalkMap k.lift.σ Y.scalars Z.scalars z (Ringed.unit k.lift.σ P)) e).mp
      (Ringed.unit_tensor k.lift.σ Y.scalars Z.scalars z P Z.T Y.T).2
end BaseChange
end Oka.Grauert.AnalyticSpace
