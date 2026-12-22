module

public import ANNSUedaBridge.StabilityMultiplier

/-! # ANNS III.3.11. Schwarz in the angle variable on a common disk. -/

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

theorem Disc.schwarz (a : Disc α r h) (hs : 0 < s) (lt : s < r)
    {d : ℝ} (hd : 0 < d) (m : ∀ u ∈ ball (α:ℂ) d, Safe h r s u)
    (hβ : α < β) (hβ' : β - α < d) (z : ℂ) (hz : z ∈ sphere (0:ℂ) 1) :
    ‖perturb h r s β z - rot α * z‖ ≤ (2*(r/s)/d) * (β-α) := by
  have b := sphere_subset_closedBall hz
  let G : ℂ → ℂ := fun u => perturb h r s u z
  have i : DifferentiableOn ℂ G (ball (α:ℂ) d) := fun u hu =>
    (a.parameter (m u hu) b).differentiableAt.differentiableWithinAt
  have j : MapsTo G (ball (α:ℂ) d) (closedBall (G α) (2*(r/s))) := by
    intro u hu
    rw [mem_closedBall,dist_eq_norm_sub]
    refine (norm_sub_le _ _).trans ?_
    rw [two_mul]
    exact add_le_add (a.range hs (m u hu) b).le (a.range hs (m _ (mem_ball_self hd)) b).le
  have l : dist (β:ℂ) (α:ℂ) = β - α := by
    rw [dist_eq_norm_sub,← Complex.ofReal_sub,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr hβ.le)]
  have e := Complex.dist_le_div_mul_dist_of_mapsTo_ball i j (mem_ball.mpr (l.trans_lt hβ'))
  rw [l,dist_eq_norm_sub,show G α = rot α * z from (a.center hs lt b).2] at e
  exact e

end Stability
end
end ANNS.ChapterIII.Dynamics
