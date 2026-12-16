import ANNS.ChapterII.PullbackStalkCriterion

open CategoryTheory TopologicalSpace ANNS ANNS.ChapterII

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000
open AlgebraicGeometry Ringed Ringed.Modules Ringed.Descent
open Frame RankDescent Twist.LocalCoordinates
open scoped TensorProduct
universe u
variable {X Y : RingedSpace.{u}} {U : Opens X} (x : X)
open Ringed.PullbackStalk
variable (f : X ⟶ Y) (M : Modules.Mod Y)

-- Pullback of germs is extension of scalars. This also specifies the map.
example (V : Opens Y) (h : atBase f x ∈ V) (s : sec M V) (r : X.presheaf.stalk x) :
    linearEquiv f x M (pure f x M r (germ M h s)) =
      r • germ ((inverse f).obj M) (show x ∈ preimage f V from h) (pullSection f M V s) :=
  pure_germ f x M r h s

-- Either direction works over arbitrary ringed spaces.
example (h : ∀ y : X, FlatAt f y) : ExactFunctor (inverse f) :=
  (exact_iff f).mpr h

example (h : ExactFunctor (inverse f)) : Modules.Flat (asModule f) :=
  (proposition_3_107_iff f).mp h
