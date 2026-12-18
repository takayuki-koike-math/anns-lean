module

public import Oka.AnalyticSpaceOpenBase

/-! Pull a section along an analytic morphism defined on an open subspace, keeping its ambient domain. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Locality Stein.Open


namespace OpenPart
variable {W X Y Z : AnalyticSpace}
variable (U : Opens X)

theorem pull_section {V : Opens Y} (r : space U ⟶ Y)
    (m : ∀ x, r.base x ∈ V) (a : Coeff Y.R V) :
    ∃ b : Coeff X.R U, ∀ x : U, (inclusion U).stalkMap x (germ X.R x.property b) =
      r.stalkMap x (germ Y.R (m x) a) := by
  let Q := pre r.base V
  let s : Coeff X.R (up U Q) := pull r.lift.σ V a
  have l : U ≤ up U Q := fun x h => (up_mem U ⟨x,h⟩).mpr (m ⟨x,h⟩)
  refine ⟨ρ X.R l s,fun x => (fromOpen X.R U x).injective ?_⟩
  exact (on_stalk U x _).trans ((StalkRing.restrict X.R l x.property s).trans
    (((congrArg (fromOpen X.R U x) (pullAt_germ r.lift x (m x) a)).trans
      (fromOpen_germ X.R U x (V := Q) (m x) s)).symm))
end OpenPart
end Oka.Grauert.AnalyticSpace
