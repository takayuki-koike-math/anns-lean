module

public import Oka.NormalizeSteinFactors
public import Oka.NormalizeModificationNormal

/-! The finite map in the Stein factorization of a normal modification is a normalization. -/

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
variable (h : IsModification u) (n : Normal B)

namespace IsModification

include h n

theorem stein_normal :
    Normal (SteinFactor.functions h.source h.target u h.proper) := by
  have := SteinFactor.hausdorff h.source h.target u h.proper
  have := SteinFactor.locally_compact h.source h.target u h.proper
  have := SteinFactor.second_countable h.source h.target u h.proper
  exact (h.stein_factors.1.structure_iff n).mp
    (SteinFactor.structure_iso h.source h.target u h.proper)

/-- In particular the connected component space in the Stein construction
is normal, and its finite map is the normalization of the original base. -/
theorem stein_normalization :
    IsNormalization (SteinFactor.finiteMap h.source h.target u h.proper) := by
  have := SteinFactor.hausdorff h.source h.target u h.proper
  have := SteinFactor.locally_compact h.source h.target u h.proper
  have := SteinFactor.second_countable h.source h.target u h.proper
  exact h.stein_factors.2.normalization (h.stein_normal n)
    (SteinFactor.finite_out h.source h.target u h.proper).finite

end IsModification
end Oka.Grauert.Normalize
