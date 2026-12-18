module

public import Oka.AnalyticSpaceBasePointFinite

/-! Point pullbacks detect surjections onto finite type modules by Nakayama. No finite generation is needed in the source. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan BaseSquare TraceChange ComplexStalk StalkModule


namespace BaseChange
variable {Y Z : AnalyticSpace} {P Q : SheafOfModules.{0} Y.R}
variable (v : P ⟶ Q)

theorem unitLinear_natural (k : Z ⟶ Y) (z : Z) (x : G Y.scalars P (k.base z)) :
    unitLinear k z Q (morph Y.scalars (k.base z) v x) =
      morph Z.scalars z ((pull k).map v) (unitLinear k z P x) :=
  Ringed.natural k.lift.σ Y.scalars Z.scalars z (Ringed.unit k.lift.σ P)
    v ((pull k).map v) (Ringed.unit k.lift.σ Q) (Ringed.unit_natural k.lift.σ v).symm x

theorem onto_of_point (k : pt ⟶ Y) (p : pt) (m : Q.IsFiniteType)
    (l : Epi ((pull k).map v)) : Function.Surjective (morph Y.scalars (k.base p) v) := by
  let _ := ring Y.T (k.base p)
  let _ := structureAt Y.scalars P (k.base p)
  let _ := structureAt Y.scalars Q (k.base p)
  let a : G Y.scalars P (k.base p) →ₗ[Y.LocalRing (k.base p)] G Y.scalars Q (k.base p) :=
    { toFun := morph Y.scalars (k.base p) v
      map_add' := map_add _
      map_smul' := act_natural Y.scalars (k.base p) v }
  change Function.Surjective a
  apply LinearMap.range_eq_top.mp
  apply StalkModule.generators Y.scalars Q (k.base p) Y.T Y.atlas m _
    (maximal Y.T (k.base p)) le_rfl
  intro x _
  obtain ⟨y,hy⟩ := (point_epic _ p).mp l (unitLinear k p Q x)
  obtain ⟨u,rfl⟩ := unit_onto k p P ((pt_closed k).onto p) y
  refine Submodule.mem_sup.mpr ⟨a u,⟨u,rfl⟩,x-a u,?_,add_sub_cancel _ _⟩
  have b := unit_kernel k p Q ((pt_closed k).onto p) (x-a u)
  dsimp only at b
  rw [pt_kernel] at b
  apply b.mp
  change unitLinear k p Q (x - morph Y.scalars (k.base p) v u) = 0
  rw [map_sub,unitLinear_natural,hy,sub_self]

theorem epi_iff_points (m : Q.IsFiniteType) :
    Epi v ↔ ∀ y : Y, Epi ((pull (pointIn y)).map v) := by
  constructor
  · intro _ y
    infer_instance
  exact fun l => (FormalLifts.stalk_epi Y.scalars v).mpr fun y =>
    onto_of_point v (pointIn y) star m (l y)
end BaseChange
end Oka.Grauert.AnalyticSpace
