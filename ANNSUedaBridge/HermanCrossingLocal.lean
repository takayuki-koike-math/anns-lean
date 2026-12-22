module

public import ANNSUedaBridge.HermanCrossingValue

/-! # ANNS III.3.11. Holomorphic induced maps on tall boxes. -/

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
open CircleKAM CircleDeg1Lift
variable {V W : CircleDeg1Liftˣ} {b c : ℝ → ℝ} {x y t α r : ℝ} {m n : ℤ} {k : ℕ}
open Complex
variable {F G B : ℂ → ℂ} {z w : ℂ} {ε : ℝ} {A : ℝ ≃o ℝ}
structure BoxChart (W : CircleDeg1Liftˣ) (u x r : ℝ) (G : ℂ → ℂ) : Prop where
  hol : AnalyticOnNhd ℂ G (box x r)
  near : ∀ z ∈ box x r, ‖G z - (z + u)‖ ≤ 1/100
  axis : ∀ y : ℝ, (y:ℂ) ∈ box x r → G y = (((W:CircleDeg1Lift) y):ℂ)

theorem Compatible.chart (c : Compatible V B A) (a : PeriodChart V F B r)
    (s : 1 ≤ r) (q : Quiet V F α ε (r+100)) (e : ε ≤ 1/100000)
    (h : x ∈ Icc (-1:ℝ) 0) (j : Fits V α x k) :
    BoxChart (c.normal.forward α) (overhang V α) x r (inducedBox V F B α k) := by
  have l (z) (p : z ∈ box x r) := q.across_lands e a h p j
  refine ⟨?_,?_,fun _ p => c.inducedBox_axis a s q e h p j⟩
  · intro z p
    exact analyticAt_const.sub
      ((a.undo (short_inside (l z p).1) (l z p).2).1.comp (q.across_control e a h p j.1).1)
  intro z p
  have m : (k:ℝ) ≤ 2 := by exact_mod_cast j.1
  rw [inducedBox,show (z+(overhang V α:ℂ)) = k-offset V α k z by unfold offset; ring,
    sub_sub_sub_cancel_left,norm_sub_rev]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (across V F B α k z) _).trans
  linarith [(q.across_control e a h p j.1).2,(a.undo (short_inside (l z p).1) (l z p).2).2.1]
end Herman
end
end ANNS.ChapterIII.Dynamics
