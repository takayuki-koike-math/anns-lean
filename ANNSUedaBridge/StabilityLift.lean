module

public import ANNSUedaBridge.StabilityTube

/-! # ANNS III.3.11. The local perturbation in the parameter and the space variables. -/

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

theorem Disc.analytic_perturb (a : Disc α r h) (hs : 0 < s) (lt : s < r)
    (m : Safe h r s u) : AnalyticOnNhd ℂ (perturb h r s u) (closedBall 0 1) := by
  intro z hz
  have t : AnalyticAt ℂ (trial h s u) z := by
    have v : AnalyticAt ℂ (fun z => h (scale s z)) z :=
      (a.hol _ (unit_small hs lt hz)).comp (f:=scale s) (by unfold Welding.scale;fun_prop)
    exact (analyticAt_const.mul v).add (v.pow 2)
  unfold perturb
  simp only [div_eq_mul_inv]
  exact ((a.on_image (m hz)).1.comp t).mul analyticAt_const

theorem Disc.parameter (a : Disc α r h) (m : Safe h r s u) (hz : z ∈ closedBall (0:ℂ) 1) :
    AnalyticAt ℂ (fun v => perturb h r s v z) u := by
  have t : AnalyticAt ℂ (fun v => trial h s v z) u := by unfold trial;fun_prop
  simp only [perturb,div_eq_mul_inv]
  exact ((a.on_image (m hz)).1.comp (f:=fun v => trial h s v z) t).mul analyticAt_const

theorem Disc.range (a : Disc α r h) (hs : 0 < s)
    (m : Safe h r s u) (hz : z ∈ closedBall (0:ℂ) 1) :
    ‖perturb h r s u z‖ < r / s := by
  rw [perturb,norm_div,Complex.norm_real,Real.norm_of_nonneg hs.le]
  exact div_lt_div_of_pos_right (mem_ball_zero_iff.mp (a.on_image (m hz)).2.1) hs

theorem Disc.lifts (a : Disc α r h) (hs : 0 < s)
    (m : Safe h r s (β:ℂ)) (hz : z ∈ closedBall (0:ℂ) 1) :
    (h ∘ scale s) (perturb h r s β z) = Quadratic.family β ((h ∘ scale s) z) := by
  rw [comp_apply,perturb,Welding.scale,mul_comm (s:ℂ),div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hs.ne'),
    (a.on_image (m hz)).2.2,trial_real]
  rfl

end Stability
end
end ANNS.ChapterIII.Dynamics
