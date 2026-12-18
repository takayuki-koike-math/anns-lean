module

public import Oka.NormalizeFunctorFinite
public import Oka.NormalizeModificationKernels

/-! Normalizing the source or both spaces of a modification. -/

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

theorem normalize_source : IsModification ((projectionMap B).comp u) := by
  have := second h.source
  exact (Normalize.normalization h.source).modification.comp h

theorem normalized :
    IsModification (inducedMap h.target h.source u h.dense_normal_part) := by
  have := second h.source
  exact h.normalize_source.lifted (normal h.source)

theorem normalized_connected (x : Branch A) :
    _root_.IsConnected (Fiber (induced h.target h.source u h.dense_normal_part) x) := by
  have := second h.source
  exact h.normalize_source.lifted_connected (normal h.source) x

theorem normalized_finite (t : ∀ x, (Fiber j x).Finite) :
    Chart (functions B) (functions A) (induced h.target h.source u h.dense_normal_part) := by
  have := second h.source
  have := second h.target
  exact h.normalized.trivial (normal h.target) (induced_fibre h.target h.source u
    h.dense_normal_part t)

end IsModification
end Oka.Grauert.Normalize
