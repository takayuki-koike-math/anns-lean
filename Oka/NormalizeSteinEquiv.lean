module

public import Oka.NormalizeSteinNormalization

/-! The component space of a normal modification is canonically biholomorphic to the normalization. -/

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

def steinEquiv : SteinFactor.Middle j ≃ₜ Branch A := by
  have := SteinFactor.hausdorff h.source h.target u h.proper
  exact (h.stein_normalization n).homeo

theorem stein_chart :
    Chart (SteinFactor.functions h.source h.target u h.proper) (functions A) (h.steinEquiv n) := by
  have := SteinFactor.hausdorff h.source h.target u h.proper
  exact (h.stein_normalization n).identification

theorem stein_base (x : SteinFactor.Middle j) :
    (h.steinEquiv n x).base = SteinFactor.δ j x :=
  (h.stein_normalization n).compare_base x

theorem stein_projection :
    SteinFactor.hom (h.steinEquiv n) ≫ projection A = SteinFactor.δ j :=
  (h.stein_normalization n).compare_projection

/-- The quotient by connected components gives the universal holomorphic lift. -/
theorem stein_factor : SteinFactor.π j ≫ SteinFactor.hom (h.steinEquiv n) =
    factor h.target h.source u h.dense_normal_part n := by
  apply factor_unique
  rw [Category.assoc,h.stein_projection,SteinFactor.factor]

end IsModification
end Oka.Grauert.Normalize
