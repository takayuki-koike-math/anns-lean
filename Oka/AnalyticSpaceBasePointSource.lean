module

public import Oka.AnalyticSpaceBaseUnitKernel
public import Oka.ResidueSpace

/-! The stalk of the actual pullback to a point, identified with the residue space of the old stalk. -/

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
variable (k : pt ⟶ Y) (p : pt) (P : SheafOfModules.{0} Y.R)

theorem unit_point_ker :
    (unitLinear k p P).ker = LocalRank.multiples Y.T Y.scalars P (k.base p) := by
  let _ := ring Y.T (k.base p)
  let _ := structureAt Y.scalars P (k.base p)
  ext x
  rw [LinearMap.mem_ker]
  have a := unit_kernel k p P ((pt_closed k).onto p) x
  dsimp only at a
  rw [pt_kernel] at a
  refine a.trans ?_
  change _ ↔ x ∈ maximal Y.T (k.base p) ^ 1 •
    (⊤ : Submodule (Y.LocalRing (k.base p)) (G Y.scalars P (k.base p)))
  rw [pow_one]

def residueEquiv :
    LocalRank.space Y.T Y.scalars P (k.base p) ≃ₗ[ℂ] G pt.scalars ((pull k).obj P) p :=
  (Submodule.quotEquivOfEq _ _ (unit_point_ker k p P).symm).trans
    ((unitLinear k p P).quotKerEquivOfSurjective (unit_onto k p P ((pt_closed k).onto p)))

theorem residue_apply (x : G Y.scalars P (k.base p)) :
    residueEquiv k p P (LocalRank.project Y.T Y.scalars P (k.base p) x) =
      unitLinear k p P x := rfl

theorem residue_dimension :
    Module.finrank ℂ (G pt.scalars ((pull k).obj P) p) =
      LocalRank.size Y.T Y.scalars P (k.base p) :=
  (residueEquiv k p P).symm.finrank_eq
end BaseChange
end Oka.Grauert.AnalyticSpace
