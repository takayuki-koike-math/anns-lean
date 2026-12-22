module

public import ANNSUedaBridge.PerezSubdiscs
public import ANNS.ChapterIII.RiemannMapTheorem

/-! # ANNS III.3.24, (265). A single analytic chart across each inner circle -/

@[expose] public section
noncomputable section

open Function Set Metric Filter TopologicalSpace
open scoped Topology

namespace ANNS.ChapterIII.Dynamics.Perez

variable {φ : ℂ → ℂ} {R r : ℝ}

/-- Rescale the closed unit disc, including its boundary. -/
theorem subdisc_rescale (φ : ℂ → ℂ) (hp : 0 < r) :
    (fun z : ℂ => φ (r * z)) '' closedBall 0 1 = φ '' closedBall 0 r := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨z,hz,rfl⟩
    refine ⟨r * z,?_,rfl⟩
    rw [mem_closedBall_zero_iff,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
    exact mul_le_of_le_one_right hp.le (mem_closedBall_zero_iff.mp hz)
  · rintro _ ⟨w,hw,rfl⟩
    refine ⟨w / r,?_,?_⟩
    · rw [mem_closedBall_zero_iff,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
      exact (div_le_one hp).mpr (mem_closedBall_zero_iff.mp hw)
    · exact congrArg φ (mul_div_cancel₀ w (Complex.ofReal_ne_zero.mpr hp.ne'))

/-- The chart and its inverse are analytic on open sets containing both
closed discs in their respective coordinates. -/
theorem subdisc_chart (hφ : AnalyticOnNhd ℂ φ (ball 0 R)) (hi : InjOn φ (ball 0 R))
    (hp : 0 < r) (hr : r < R) :
    ∃ η : OpenPartialHomeomorph ℂ ℂ,
      (η : ℂ → ℂ) = (fun z => φ (r * z)) ∧ closedBall (0 : ℂ) 1 ⊆ η.source ∧
      η '' closedBall (0 : ℂ) 1 = φ '' closedBall 0 r ∧
      AnalyticOnNhd ℂ η η.source ∧ AnalyticOnNhd ℂ η.symm η.target := by
  let U := (fun z : ℂ => (r : ℂ) * z) ⁻¹' ball 0 R
  have ho : IsOpen U := isOpen_ball.preimage (continuous_const.mul continuous_id)
  have hs : closedBall (0 : ℂ) 1 ⊆ U := by
    intro z hz
    change (r : ℂ) * z ∈ ball 0 R
    rw [mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
    exact lt_of_le_of_lt (mul_le_of_le_one_right hp.le (mem_closedBall_zero_iff.mp hz)) hr
  have ha : AnalyticOnNhd ℂ (fun z : ℂ => φ (r * z)) U := by
    intro z hz
    exact (hφ ((r : ℂ) * z) hz).comp (analyticAt_const.mul analyticAt_id)
  have hu : InjOn (fun z : ℂ => φ (r * z)) U := by
    intro z hz w hw he
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hp.ne')
      (hi (show (r : ℂ) * z ∈ ball 0 R from hz) (show (r : ℂ) * w ∈ ball 0 R from hw) he)
  have h := Uniformization.biholomorphic ho ha hu
  exact ⟨h.homeo,rfl,hs,subdisc_rescale φ hp,h.forward,h.backward⟩

end ANNS.ChapterIII.Dynamics.Perez
