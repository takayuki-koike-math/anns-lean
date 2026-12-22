module

public import ANNS.ChapterIII.RegularSingularCover

/-! # ANNS III.2.96. A fixed differentiable cutoff and its global derivative bound. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2270000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.RegularIntegration

set_option backward.defeqAttrib.useBackward true
open ANNS.ChapterIII ComplexTangent ComplexGeometry Metric Set Filter Function
open scoped Topology ContDiff Manifold
variable {n k : ℕ} {c x : H n} {r : ℝ}
variable {ι : Type}

/-- A fixed smooth profile, equal to zero on the unit ball and to one
outside the double ball. Only its translates and dilations will be used. -/
def unitBump (n : ℕ) : ContDiffBump (0 : H n) := ⟨1,2,by norm_num,by norm_num⟩

def outsideUnit (x : H n) : ℂ := 1 - (unitBump n x : ℂ)

theorem outside_smooth : ContDiff ℝ ∞ (outsideUnit (n := n)) :=
  contDiff_const.sub (Complex.ofRealCLM.contDiff.comp (unitBump n).contDiff)

theorem outside_small (hx : ‖x‖ ≤ 1) : outsideUnit x = 0 := by
  have h : unitBump n x = 1 := (unitBump n).one_of_mem_closedBall (by
    rw [mem_closedBall,dist_zero_right]; exact hx)
  simp [outsideUnit,h]

theorem outside_far (hx : 2 ≤ ‖x‖) : outsideUnit x = 1 := by
  have h : unitBump n x = 0 := (unitBump n).zero_of_le_dist (by rw [dist_zero_right]; exact hx)
  simp [outsideUnit,h]

theorem outside_norm (x : H n) : ‖outsideUnit x‖ ≤ 1 := by
  have h0 : 0 ≤ unitBump n x := (unitBump n).nonneg
  have h1 : unitBump n x ≤ 1 := (unitBump n).le_one
  rw [outsideUnit, ← Complex.ofReal_one, ← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr h1)]
  exact sub_le_self _ h0

theorem outside_derivative (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : H n, ‖fderiv ℝ outsideUnit x‖ ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : H n) 2).exists_bound_of_continuousOn
    (outside_smooth.continuous_fderiv (by simp)).continuousOn
  refine ⟨C,(norm_nonneg _).trans (hC _ (mem_closedBall_self (by norm_num))),fun x => ?_⟩
  by_cases hx : x ∈ closedBall (0 : H n) 2
  · exact hC _ hx
  have he : outsideUnit =ᶠ[𝓝 x] fun _ => (1:ℂ) := by
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
    have ht : 2 < ‖y‖ := by
      simpa only [mem_compl_iff,mem_closedBall,dist_zero_right,not_le] using hy
    exact outside_far ht.le
  rw [he.fderiv_eq,fderiv_const_apply,norm_zero]
  exact (norm_nonneg _).trans (hC _ (mem_closedBall_self (by norm_num)))

end ANNS.ChapterIII.RegularIntegration
