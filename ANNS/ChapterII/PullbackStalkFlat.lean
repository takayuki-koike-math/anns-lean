module

public import ANNS.ChapterII.PullbackStalkCriterion

/-! # ANNS II.3.99 and II.3.107. Flatness commutes with arbitrary scalar extension and tensor products. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.PullbackStalk

open Modules Descent Descent.Frame RankDescent Twist.LocalCoordinates TensorStalk
open scoped TensorProduct
universe u
variable {X Y : RingedSpace.{u}} (f : X ⟶ Y) (x : X) {U : Opens Y} {V : Opens X}


variable {M N : Modules.Mod Y}

/-- Pullback preserves flat objects even when pullback itself is not exact. -/
theorem flat_pullback (h : Modules.Flat M) : Modules.Flat ((inverse f).obj M) := by
  apply (TensorStalk.flat_iff _).mpr
  intro y
  let := algebra f y
  have := (TensorStalk.flat_iff M).mp h (atBase f y)
  exact Module.Flat.of_linearEquiv (linearEquiv f y M).symm

/-- The tensor product of two flat sheaves of modules is flat. -/
theorem flat_tensor (hM : Modules.Flat M) (hN : Modules.Flat N) :
    Modules.Flat ((Modules.tensor N).obj M) := by
  apply (TensorStalk.flat_iff _).mpr
  intro y
  have := (TensorStalk.flat_iff M).mp hM y
  have := (TensorStalk.flat_iff N).mp hN y
  exact Module.Flat.of_linearEquiv (tensorEquiv M N y)

end ANNS.ChapterII.Ringed.PullbackStalk
