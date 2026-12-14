module

public import ANNS.ChapterI.BracketConvention

/-! # ANNS I.3.4 — the distance function induced by a Hermitian metric
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology TopologicalSpace

namespace ANNS.Conventions

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem distance_from_metric (x y : V) :
    dist x y = Real.sqrt (bracket (x-y) (x-y)).re :=
  (dist_eq_norm x y).trans (norm_eq_sqrt_re_inner (𝕜 := ℂ) _)

theorem distance_sq (x y : V) : dist x y ^ 2 = (bracket (x-y) (x-y)).re := by
  rw [distance_from_metric,Real.sq_sqrt]
  exact inner_self_nonneg (𝕜 := ℂ) (x := x-y)

end ANNS.Conventions
