module

public import Oka.AnalyticSpaceBaseFlat
public import Oka.SharpStalk

/-! Flatness of the analytic map is flatness of its structure module over the base. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan BaseSquare TraceChange ComplexStalk StalkModule


namespace BaseChange
variable {X Y : AnalyticSpace} (f : X ⟶ Y) (x : X)

abbrev functions (X : AnalyticSpace) := SheafOfModules.unit X.R

theorem flat_structure : FlatAt f x ↔ FlatOver f.lift (functions X) X.scalars x := by
  let _ := (f.stalkMap x).toAlgebra
  let _ := structureAt X.scalars (functions X) x
  let _ := Module.compHom (G X.scalars (functions X) x) (f.stalkMap x)
  let _ := IsScalarTower.of_compHom (Y.LocalRing (f.base x)) (X.LocalRing x)
    (G X.scalars (functions X) x)
  let e := (Nullstellensatz.unitEquiv X.scalars x).restrictScalars (Y.LocalRing (f.base x))
  change Module.Flat (Y.LocalRing (f.base x)) (X.LocalRing x) ↔
    Module.Flat (Y.LocalRing (f.base x)) (G X.scalars (functions X) x)
  exact ⟨fun _ => Module.Flat.of_linearEquiv e.symm,fun _ => Module.Flat.of_linearEquiv e⟩

theorem structure_along (f : X ⟶ Y) (l : ∀ x, FlatAt f x) (p : Y) :
    FlatAlong f.lift (functions X) p X.scalars :=
  fun x _ => (flat_structure f x).mp (l x)
end BaseChange
end Oka.Grauert.AnalyticSpace
