module

public import ANNSUedaBridge.HermanCrossingInput

/-! # ANNS III.3.11. The error on the initial box before correcting by integer periods. -/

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

theorem Quiet.across_start (q : Quiet V F α ε (r+100)) (e : ε ≤ 1/100000)
    (a : PeriodChart V F B r) (h : x ∈ Icc (-1:ℝ) 0) (p : z ∈ box x r) :
    AnalyticAt ℂ (across V F B α 0) z ∧
      ‖across V F B α 0 z - offset V α 0 z‖ ≤ 2/10000 := by
  obtain ⟨j,l⟩ := a.minus h p
  have o : ε ≤ 1/4 := by linarith
  have u : ‖B (-z)‖ ≤ r+100-10 := by linarith
  refine ⟨(q.transport_hol o u).comp (f:=fun y => B (-y)) j,?_⟩
  have w : 20*(ε/(r+100)) ≤ 1/10000 := by
    rw [← mul_div_assoc,div_le_iff₀ q.height]
    linarith [q.tall]
  unfold across offset
  rw [iterate_zero_apply,Nat.cast_zero,add_zero]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (B (-z)-overhang V α) _).trans
  rw [sub_sub_sub_cancel_right]
  linarith only [q.transport_error o u,a.near (-z),w]

theorem Quiet.offset_bound (q : Quiet V F α ε (r+100)) (e : ε ≤ 1/4)
    (h : x ∈ Icc (-1:ℝ) 0) (p : z ∈ box x r) (l : k ≤ 2) :
    ‖offset V α k z‖ ≤ r+7 := by
  rw [offset]
  apply (norm_add_le _ _).trans
  apply (add_le_add_left (norm_sub_le _ _) _).trans
  rw [norm_neg,norm_real,Real.norm_eq_abs,abs_of_pos (q.overhang_bounds e).1,norm_natCast]
  have m : (k:ℝ) ≤ 2 := by exact_mod_cast l
  linarith [box_magnitude h p,(q.overhang_bounds e).2]

end Herman
end
end ANNS.ChapterIII.Dynamics
