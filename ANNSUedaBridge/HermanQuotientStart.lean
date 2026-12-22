module

public import ANNSUedaBridge.HermanQuotientBox

/-! # ANNS III.3.11. Initial error for the scaled negative return. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Herman
open CircleKAM Renormalization CircleDeg1Lift Convergents
variable {V H P Q W : CircleDeg1Liftˣ} {θ α E L M x y z u v t a b : ℝ}
  {n k j i m : ℕ} {p : ℤ}
open Complex
variable {F G J : ℂ → ℂ} {w h ξ ζ : ℂ} {s r R d K C : ℝ}
variable {B : ℂ → ℂ} {A : ℝ ≃o ℝ} {ε : ℝ}
def crossing (P : CircleDeg1Liftˣ) (F G B : ℂ → ℂ) (k : ℕ) (w : ℂ) :=
  (scaled P F)^[k] (scaled P G (B (-w)))

theorem crossing_succ (P : CircleDeg1Liftˣ) (F G B : ℂ → ℂ) (k : ℕ) (w : ℂ) :
    crossing P F G B (k+1) w = scaled P F (crossing P F G B k w) :=
  iterate_succ_apply' _ _ _

theorem ReturnPair.crossing_start (q : ReturnPair P Q F G (r+100) b d) (e : d ≤ 1/100000)
    (a : PeriodChart P F B r) (i : x ∈ Icc (-1:ℝ) 0) (p : w ∈ box x r) :
    AnalyticAt ℂ (crossing P F G B 0) w ∧
      ‖crossing P F G B 0 w - predicted b 0 w‖ ≤ 2/10000 := by
  obtain ⟨j,l⟩ := a.minus i p
  have m : B (-w) ∈ closedBall 0 (r+100) := by
    rw [mem_closedBall,dist_zero_right]
    linarith
  refine ⟨(q.hol _ m).comp (f:=fun y => B (-y)) j,?_⟩
  unfold crossing predicted
  rw [iterate_zero_apply,Nat.cast_zero,add_zero]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (B (-w)-b) _).trans
  rw [sub_sub_sub_cancel_right]
  linarith only [q.bound _ m,a.near (-w),e]
end Herman
end
end ANNS.ChapterIII.Dynamics
