module

public import ANNSUedaBridge.SmoothTraceSeries

/-! # ANNS III.3.11. Prescribed exact radius, smooth boundary and uniform approximation. -/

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
namespace Stability
open Schroeder SmallCycles
variable {α β C c M : ℝ} {q n m j N : ℕ}

open Welding
variable {r s R : ℝ} {h k : ℂ → ℂ} {x y z : ℂ}

variable {p : Series} {u : ℂ}

variable {g : ℂ → ℂ} {t : ℝ}

open SiegelMajorant
variable {b a : ℕ → ℂ}

variable {i l : ℕ}

open scoped ContDiff
variable {d e : Data} {ε : ℝ}


/-- Perturbation on a smaller circle. Neither an arithmetic hypothesis
on the first angle nor smoothness of its maximal circle is needed. -/
theorem exact_smooth (u : Disc α t h) (hr : 0 < r) (v : r < t) (he : 0 < ε) :
    ∃ β, α < β ∧ β < α+ε ∧ Irrational β ∧ Exact β r ∧
      Linearizing (Quadratic.family β) (rot β) (evaluate β) ∧
      (normal β).radius = ENNReal.ofReal r ∧
      HasFPowerSeriesOnBall (evaluate β) (normal β) 0 (normal β).radius ∧
      ContinuousOn (evaluate β) (closedBall 0 r) ∧
      ContDiff ℝ ∞ ((evaluate β ∘ Welding.scale r) ∘ turn) ∧
      (∀ z ∈ closedBall (0:ℂ) r, ‖evaluate β z - h z‖ < ε) ∧
      ∀ k : ℕ, Summable (fun j : ℕ => (j:ℝ)^k * r^j * ‖factors β j‖) := by
  obtain ⟨x,w,q,b,e,c⟩ := approximation (show Available α t from ⟨h,u⟩) hr v he
  refine ⟨x.1,q,b,e.1.irrational,e,e.1.linearizing,e.radius,?_,continuous_evaluate hr w,
    smooth_evaluate hr w,fun _ hz => (u.close hr v w hz).trans_lt c,space_moments hr x w⟩
  rw [e.radius]
  exact e.1.evaluate_powers

theorem larger_disk (u : Linearizing (Quadratic.family α) (rot α) h)
    (hr : 0 < r) (v : AnalyticOnNhd ℂ h (closedBall 0 r)) :
    ∃ t, r < t ∧ Disc α t h := by
  obtain ⟨s,hs,b⟩ := (isCompact_closedBall 0 r).exists_cthickening_subset_open
    (isOpen_analyticAt ℂ h) (show closedBall 0 r ⊆ {x | AnalyticAt ℂ h x} from v)
  rw [cthickening_closedBall hs.le hr.le] at b
  exact ⟨s+r,by linarith,by positivity,u,fun _ x => b (ball_subset_closedBall x)⟩

end Stability
end
end ANNS.ChapterIII.Dynamics
