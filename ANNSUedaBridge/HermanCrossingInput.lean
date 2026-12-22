module

public import ANNSUedaBridge.HermanCrossingCorrection

/-! # ANNS III.3.11. Change of scale before correcting the last interval. -/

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

theorem PeriodChart.minus (a : PeriodChart V F B r) (h : x ∈ Icc (-1:ℝ) 0)
    (p : z ∈ box x r) :
    AnalyticAt ℂ (fun t => B (-t)) z ∧ ‖B (-z)‖ ≤ r+4 := by
  have k := a.buffer (box_input h p) (by rw [neg_im,abs_neg]; linarith [p.2])
  refine ⟨(k.reg (mem_closedBall_self (by norm_num))).comp (f:=fun t : ℂ => -t)
    analyticAt_id.neg,?_⟩
  have l := norm_le_norm_sub_add (B (-z)) (-z)
  rw [norm_neg] at l
  linarith [box_magnitude h p,a.near (-z)]

def across (V : CircleDeg1Liftˣ) (F B : ℂ → ℂ) (α : ℝ) (k : ℕ) (z : ℂ) :=
  (scaled V F)^[k] (transport V F α (B (-z)))

theorem across_succ (V : CircleDeg1Liftˣ) (F B : ℂ → ℂ) (α : ℝ) (k : ℕ) (z : ℂ) :
    across V F B α (k+1) z = scaled V F (across V F B α k z) :=
  iterate_succ_apply' _ _ _

theorem offset_succ (V : CircleDeg1Liftˣ) (α : ℝ) (k : ℕ) (z : ℂ) :
    offset V α (k+1) z = offset V α k z + 1 := by
  rw [offset,offset,Nat.cast_succ,add_assoc]

end Herman
end
end ANNS.ChapterIII.Dynamics
