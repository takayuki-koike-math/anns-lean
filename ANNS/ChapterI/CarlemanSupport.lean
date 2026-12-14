module

public import ANNS.ChapterI.CarlemanSquares

/-! # Supports of the conjugated current and of the scalar operator
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace ANNS.Carleman
open Metric

variable {n : ℕ} {a : Mat n} {u v φ : Scalar n} {Y Z : Vec n} {x : X n}

theorem op_zero (a : Mat n) (h : u =ᶠ[𝓝 x] 0) : op a u x = 0 :=
  div_zero (flux_zero a h)

theorem lift_zero (φ : Scalar n) (s τ : ℝ) (h : u =ᶠ[𝓝 x] 0) :
    lift φ s τ u =ᶠ[𝓝 x] 0 := by
  filter_upwards [h] with y hy
  simp [lift,hy]

theorem boundary_zero (a : Mat n) (φ : Scalar n) (H τ : ℝ)
    (h : v =ᶠ[𝓝 x] 0) (i : Fin n) :
    boundary a φ H τ v i =ᶠ[𝓝 x] 0 := by
  filter_upwards [h,eventually_all.mpr (flux_zero a h)] with y hy hF
  simp [boundary,current,scale,energy,along,hF,hy]

theorem op_compact (a : Mat n) (h : HasCompactSupport u) : HasCompactSupport (op a u) := by
  refine HasCompactSupport.of_support_subset_isCompact (show IsCompact (tsupport u) from h) ?_
  intro x hx
  by_contra h'
  exact hx (op_zero a (notMem_tsupport_iff_eventuallyEq.mp h'))

theorem boundary_compact (a : Mat n) (φ : Scalar n) (H s τ : ℝ)
    (h : HasCompactSupport u) (i : Fin n) :
    HasCompactSupport (boundary a φ H τ (lift φ s τ u) i) := by
  refine HasCompactSupport.of_support_subset_isCompact (show IsCompact (tsupport u) from h) ?_
  intro x hx
  by_contra h'
  exact hx (boundary_zero a φ H τ (lift_zero φ s τ
    (notMem_tsupport_iff_eventuallyEq.mp h')) i).eq_of_nhds

theorem boundary_smooth (ha : Regular a) (hp : ContDiff ℝ ∞ φ) (H s τ : ℝ)
    (hu : ContDiff ℝ ∞ u) : Smooth (boundary a φ H τ (lift φ s τ u)) :=
  current_smooth ha (flux_smooth ha hp) (along_smooth (flux_smooth ha hp) hp)
    H τ (lift_smooth hp s τ hu)

end ANNS.Carleman
