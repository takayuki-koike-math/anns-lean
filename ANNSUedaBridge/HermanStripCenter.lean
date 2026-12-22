module

public import ANNSUedaBridge.HermanStripVertical

/-! # ANNS III.3.11. Uniform bounds after centering each iterate at the origin. -/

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
open CircleKAM CircleDeg1Lift Complex
variable {θ r R s t x y : ℝ} {V L : CircleDeg1Liftˣ} {F G : ℂ → ℂ}
  {z w : ℂ} {n m : ℕ}

def centered (F : ℂ → ℂ) (n : ℕ) (z : ℂ) := F^[n] z - F^[n] 0

theorem Traps.center_hol (a : Traps V F r R) (n : ℕ) :
    AnalyticOnNhd ℂ (centered F n) (strip r) :=
  fun z hz => (a.iterate_hol n z hz).sub analyticAt_const

theorem Traps.center_axis (a : Traps V F r R) (n : ℕ) (x : ℝ) :
    centered F n x = ↑(((V:CircleDeg1Lift)^n) x - ((V:CircleDeg1Lift)^n) 0 : ℝ) := by
  unfold centered
  rw [ofReal_sub,← a.iterate_axis,← a.iterate_axis,ofReal_zero]

theorem Traps.center_bound (a : Traps V F r R) (n : ℕ) (hz : z ∈ strip (r/2)) :
    ‖centered F n z‖ ≤ 2*R + (1 + ‖z‖) := by
  have p : ‖↑z.im * I‖ ≤ r/2 := by
    rw [norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs]
    exact (show |z.im| < r/2 from hz).le
  have b := a.near_axis n z.re p
  rw [re_add_im] at b
  rw [show centered F n z = (F^[n] z - F^[n] ↑z.re) + centered F n z.re by
    unfold centered; abel]
  apply (norm_add_le _ _).trans
  refine add_le_add b ?_
  rw [a.center_axis,norm_real,Real.norm_eq_abs]
  exact (real_shift_le _ z.re).trans (by gcongr; exact abs_re_le_norm z)

def cesaro (F : ℂ → ℂ) (n : ℕ) (z : ℂ) :=
  (∑ k ∈ Finset.range n, centered F k z) / (n : ℂ)

theorem Traps.sum_hol (a : Traps V F r R) (n : ℕ) :
    AnalyticOnNhd ℂ (fun z => ∑ k ∈ Finset.range n, centered F k z) (strip r) := by
  induction n with
  | zero => simpa using (analyticOnNhd_const (v:=(0:ℂ)) (s:=strip r) (𝕜:=ℂ))
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    exact fun z hz => (ih z hz).add (a.center_hol n z hz)

theorem Traps.cesaro_hol (a : Traps V F r R) (n : ℕ) :
    AnalyticOnNhd ℂ (cesaro F n) (strip (r/2)) := by
  intro z hz
  have u : z ∈ strip r := (show |z.im| < r/2 from hz).trans (by linarith [a.inner])
  unfold cesaro
  simp only [div_eq_mul_inv]
  exact (a.sum_hol n z u).mul analyticAt_const

end Herman
end
end ANNS.ChapterIII.Dynamics
