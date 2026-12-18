module

public import Oka.NormalizeModificationDense
public import Oka.NormalizeFactorProper

/-! Lifting a holomorphic map between reduced spaces to their normalizations. -/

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
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y]
variable (a : Atlas A) (b : Atlas B) (u : Grauert.Map B A j) (d : Dense (normalPart A j))

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem normalized_dense (b : Atlas B) (d : Dense (normalPart A j)) :
    Dense (normalPart A (projection B ≫ j)) :=
  (normalization b).modification.dense_preimage d

/-- Map between the canonical normalizations. The only condition on the
map is density of the inverse image of the normal locus. -/
def induced : TopCat.of (Branch B) ⟶ TopCat.of (Branch A) :=
  factor a (atlas b) ((projectionMap B).comp u) (normalized_dense b d) (normal b)

def inducedMap : Grauert.Map (functions B) (functions A) (induced a b u d) :=
  factorMap a (atlas b) ((projectionMap B).comp u) (normalized_dense b d) (normal b)

theorem induced_projection : induced a b u d ≫ projection A = projection B ≫ j :=
  factor_projection a (atlas b) ((projectionMap B).comp u) (normalized_dense b d) (normal b)

theorem induced_base (z : Branch B) : (induced a b u d z).base = j z.base :=
  factor_base a (atlas b) ((projectionMap B).comp u) (normalized_dense b d) (normal b) z

theorem induced_unique {t : TopCat.of (Branch B) ⟶ TopCat.of (Branch A)}
    (e : t ≫ projection A = projection B ≫ j) : t = induced a b u d :=
  factor_unique a (atlas b) ((projectionMap B).comp u) (normalized_dense b d) (normal b) e

theorem induced_proper (h : IsProperMap j) : IsProperMap (induced a b u d) :=
  proper_left (induced_projection a b u d) (h.comp (proper B))
end Oka.Grauert.Normalize
