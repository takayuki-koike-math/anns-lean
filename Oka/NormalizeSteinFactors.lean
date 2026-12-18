module

public import Oka.NormalizeModificationFactors
public import Oka.SteinFactorization

/-! Stein factorization of a modification consists of two modifications. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Second FiniteMap
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {r s : Y → ℂ}
variable {j : TopCat.of Y ⟶ TopCat.of X} {q : Y}
variable {u : Grauert.Map B A j}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (h : IsModification u)

namespace IsModification

include h

theorem stein_factors :
    IsModification (SteinFactor.connectedMap h.source h.target u h.proper) ∧
    IsModification (SteinFactor.finiteMap h.source h.target u h.proper) := by
  have := SteinFactor.hausdorff h.source h.target u h.proper
  have := SteinFactor.locally_compact h.source h.target u h.proper
  have := SteinFactor.second_countable h.source h.target u h.proper
  exact h.factors (SteinFactor.atlas h.source h.target u h.proper)
    _ _ (SteinFactor.factor j) (SteinFactor.quotient j).surjective

end IsModification
end Oka.Grauert.Normalize
