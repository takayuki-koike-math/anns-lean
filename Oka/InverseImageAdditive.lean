module

public import Oka.ClosedSupportUnit
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

/-! Additivity of the inverse image of abelian sheaves. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ClosedSupport
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Cartan Transfer
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {F G : AbSheaf X} {f : TopCat.of X ⟶ TopCat.of Y}
variable {L N : AbSheaf Y} {U V W : Opens Y} {D P Q : Opens X}
variable (h : Topology.IsClosedEmbedding f)


attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryCoproducts

scoped instance additive (f : TopCat.of X ⟶ TopCat.of Y) : (inverseImage f).Additive := by
  have : (inverseImage f).IsLeftAdjoint := (adjunction f).isLeftAdjoint
  exact Functor.additive_of_preservesBinaryBiproducts (inverseImage f)

end Oka.Grauert.ClosedSupport
