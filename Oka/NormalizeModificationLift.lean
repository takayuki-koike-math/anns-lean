module

public import Oka.NormalizeSteinEquiv

/-! The canonical lift to the normalization is again a modification, with connected fibres and unchanged structure sheaf. -/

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
variable (h : IsModification u) (n : Normal B)

namespace IsModification

abbrev toNormalization : TopCat.of Y ⟶ TopCat.of (Branch A) :=
  factor h.target h.source u h.dense_normal_part n

abbrev toNormalizationMap : Grauert.Map B (functions A) (h.toNormalization n) :=
  factorMap h.target h.source u h.dense_normal_part n

theorem over : h.toNormalization n ≫ projection A = j :=
  factor_projection h.target h.source u h.dense_normal_part n

variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]

theorem lifted_onto : Function.Surjective (h.toNormalization n) := by
  unfold toNormalization
  rw [← h.stein_factor n]
  exact (h.steinEquiv n).surjective.comp (SteinFactor.quotient j).surjective

theorem lifted : IsModification (h.toNormalizationMap n) := by
  have := second h.target
  exact (h.factors (atlas h.target) (h.toNormalizationMap n) (projectionMap A)
    (h.over n) (h.lifted_onto n)).1

theorem lifted_connected (z : Branch A) :
    _root_.IsConnected (Fiber (h.toNormalization n) z) := by
  have := second h.target
  exact (h.lifted n).connected (normal h.target z)

theorem lifted_iso : IsIso (h.toNormalizationMap n).ringMap := by
  have := second h.target
  exact (h.lifted n).structure_iso (normal h.target)

end IsModification
end Oka.Grauert.Normalize
