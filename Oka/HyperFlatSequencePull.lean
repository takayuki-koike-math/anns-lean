module

public import Oka.HyperFlatSequence

/-! Exactness after arbitrary base change tested only at points hit by the new base. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 164000
open AnalyticSpace BaseChange Tensor BundleMap ComplexStalk StalkModule LocalRank
open Hyper.Exchange ComposableArrows
attribute [local instance] StalkModule.structureAt Projection.pull_additive
variable {Y Z : AnalyticSpace}
variable {S : Exchange.Row (SheafOfModules.{0} Y.R)} {y : Y}

theorem pull_sequence (t : S.Exact) (k : Z ⟶ Y) (h : ∀ z, FlatSequenceAt S (k.base z)) :
    (S.map (pull k)).Exact where
  left n m e := pull_pair (t.left n m e) k (fun z => (h z).f t m)
  middle n := pull_pair (t.middle n) k (fun z => (h z).g t n)
  right n m e := pull_pair (t.right n m e) k (fun z => (h z).δ t n m e)
end Oka.Grauert.AnalyticSpace.Cohomology
