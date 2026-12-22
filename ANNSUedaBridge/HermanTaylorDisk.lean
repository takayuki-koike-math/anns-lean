module

public import ANNSUedaBridge.HermanSchwarzianNext

/-! # ANNS III.3.11. Uniform oscillation on complex disks along the lift. -/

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
variable {F G J : ℂ → ℂ} {w h ξ ζ : ℂ} {s r d K C : ℝ}
theorem BandLift.disk_hol (a : BandLift V F r) (x : ℝ) :
    AnalyticOnNhd ℂ F (closedBall (x:ℂ) r) :=
  a.hol.mono (CircleKAM.buffer (real_mem le_rfl x) (by linarith))

theorem BandLift.compact_bound (a : BandLift V F r) :
    ∃ M : ℝ, 0 < M ∧ ∀ z ∈ band r, ‖z‖ ≤ 1+r → ‖F z‖ ≤ M := by
  let S := closedBall (0:ℂ) (1+r) ∩ band r
  have c : IsCompact S := (isCompact_closedBall _ _).inter_right
    (isClosed_le Complex.continuous_im.abs continuous_const)
  obtain ⟨M,b⟩ := c.exists_bound_of_continuousOn (a.hol.continuousOn.mono inter_subset_right)
  exact ⟨max 1 M,zero_lt_one.trans_le (le_max_left _ _),fun z h l =>
    (b z ⟨mem_closedBall_zero_iff.mpr l,h⟩).trans (le_max_right _ _)⟩

theorem BandLift.oscillation (a : BandLift V F r) :
    ∃ M : ℝ, 0 < M ∧ ∀ x : ℝ, MapsTo F (ball (x:ℂ) r) (closedBall (F x) M) := by
  obtain ⟨B,p,b⟩ := a.compact_bound
  refine ⟨2*B,by positivity,fun x z l => ?_⟩
  have i := real_mem a.pos.le x
  have j := CircleKAM.buffer (real_mem le_rfl x) (show 0+r ≤ r by simp)
    (ball_subset_closedBall l)
  let n : ℤ := -⌊x⌋
  have f : ‖(x:ℂ)+n‖ ≤ 1 := by
    rw [show (x:ℂ)+n = ((Int.fract x:ℝ):ℂ) by simp [n,Int.fract,sub_eq_add_neg],
      norm_real,Real.norm_eq_abs,abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  have k : ‖z+n‖ ≤ 1+r := by
    have v := norm_le_norm_sub_add (z+n) ((x:ℂ)+n)
    rw [add_sub_add_right_eq_sub] at v
    rw [mem_ball,dist_eq_norm] at l
    linarith
  rw [mem_closedBall,dist_eq_norm]
  have q : ‖F z - F x‖ ≤ ‖F (z+n)‖ + ‖F (x+n)‖ := by
    rw [a.shift j,a.shift i]
    simpa only [add_sub_add_right_eq_sub] using norm_sub_le (F z+n) (F x+n)
  have sh (w : ℂ) (h : w ∈ band r) : w+n ∈ band r := by simpa [band] using h
  linarith [b _ (sh _ j) k,b _ (sh _ i) (by linarith [a.pos])]
end Herman
end
end ANNS.ChapterIII.Dynamics
