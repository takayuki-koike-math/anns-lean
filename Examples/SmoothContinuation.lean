module

import ANNS.ChapterI.CarlemanBall

/-! ANNS I.8.65. No separate scalar or system unique-continuation hypothesis. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 250000
open Set Function Topology Bundle MeasureTheory TopologicalSpace ANNS UniqueContinuation
open scoped ContDiff Manifold


example (n r : ℕ) : BallPrinciple (Pi.basisFun ℝ (Fin n)) (Fin r → ℂ) :=
  Carleman.ball_principle n _
