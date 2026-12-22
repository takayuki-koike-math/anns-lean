module

public import ANNSUedaBridge.NewtonHomological

/-! # ANNS III.3.13(i). The normalized linear correction and its uniform bound. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Newton
open Schroeder SmallCycles
variable {μ z w : ℂ} {f u T : ℂ → ℂ} {r s d ε M C : ℝ} {n N : ℕ}

open SiegelMajorant

structure Correction (μ : ℂ) (f u : ℂ → ℂ) (r M : ℝ) : Prop where
  hol : AnalyticOnNhd ℂ u (closedBall 0 r)
  zero : u 0 = 0
  tangent : deriv u 0 = 0
  size : ∀ z ∈ closedBall (0:ℂ) r, ‖u z‖ ≤ M
  solve : ∀ z ∈ closedBall (0:ℂ) r, μ*u z - u (μ*z) = f z

/-- A right inverse of the linearized conjugacy equation, bounded from
radius r to radius r − 2d by a fixed power of 1/d. -/
theorem Arithmetic.correction (a : Arithmetic μ N)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 r)) (e : f 0 = 0) (e' : deriv f 0 = 0)
    (b : ∀ z ∈ closedBall (0:ℂ) r, ‖f z‖ ≤ ε)
    (hd : 0 < d) (hd' : 2*d < r) (hr : r ≤ 1) :
    ∃ u, Correction μ f u (r-2*d) (loss N d * ε) := by
  have pr : 0 < r := by linarith
  obtain ⟨p,hp⟩ := hf 0 (mem_closedBall_self pr.le)
  have ps : 0 < r-d := by linarith
  have h := a.summable hf hp b hd (by linarith) hr
  let q := expansion (steps μ p)
  have hq : ENNReal.ofReal (r-d) ≤ q.radius := by
    rw [ENNReal.ofReal]
    apply q.le_radius_of_summable
    simpa only [q,expansion,FormalMultilinearSeries.ofScalars_norm,
      Real.coe_toNNReal _ ps.le] using h.1
  have d₀ := ENNReal.ofReal_pos.mpr ps
  have u := (q.hasFPowerSeriesOnBall (d₀.trans_le hq)).mono d₀ hq
  have hu := u.analyticOnNhd
  rw [eball_ofReal] at hu
  have w := exponent u.hasFPowerSeriesAt
  have l : closedBall (0:ℂ) (r-2*d) ⊆ ball 0 (r-d) := closedBall_subset_ball (by linarith)
  refine ⟨q.sum,hu.mono l,w.1.symm.trans ?_,w.2.symm.trans ?_,?_,?_⟩
  · simp [q,steps]
  · simp [q,steps]
  · intro z hz
    have c := Stability.series_sum u (by rw [eball_ofReal];exact l hz :
      z ∈ eball (0:ℂ) (ENNReal.ofReal (r-d)))
    unfold q at c
    rw [expansion_coeff] at c
    refine (c.norm_le_of_bounded h.1.hasSum ?_).trans h.2
    intro j
    rw [norm_mul,norm_pow,mul_comm]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg z) (mem_ball_zero_iff.mp (l hz)).le _) (norm_nonneg _)
  have g : AnalyticOnNhd ℂ (fun z => μ*q.sum z - q.sum (μ*z)) (ball 0 (r-d)) := by
    intro z hz
    have h₁ : μ*z ∈ ball (0:ℂ) (r-d) := by
      rw [mem_ball_zero_iff,norm_mul,a.unit,one_mul]; exact mem_ball_zero_iff.mp hz
    exact (analyticAt_const.mul (hu z hz)).sub
      ((hu _ h₁).comp (f := fun z => μ*z) (analyticAt_const.mul analyticAt_id))
  have j := hf.mono ((ball_subset_ball (sub_le_self r hd.le)).trans ball_subset_closedBall)
  apply EqOn.mono l
  apply g.eqOn_of_preconnected_of_eventuallyEq j (convex_ball _ _).isPreconnected (mem_ball_self ps)
  obtain ⟨R,hR⟩ := hp
  filter_upwards [ball_mem_nhds _ ps,eball_mem_nhds (0:ℂ) hR.r_pos] with z hz hz'
  exact a.identity hR e e' u hz hz'

end Newton
end
end ANNS.ChapterIII.Dynamics
