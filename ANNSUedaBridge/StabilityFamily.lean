module

public import ANNSUedaBridge.StabilityCauchy

/-! # ANNS III.3.11. The quadratic family in the coordinates of the unperturbed disk. -/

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

/-- The parameter is complex for the Schwarz estimate. -/
def trial (h : ℂ → ℂ) (s : ℝ) (u z : ℂ) : ℂ :=
  Complex.exp (2 * (Real.pi:ℂ) * u * Complex.I) * h (scale s z) + h (scale s z)^2

def perturb (h : ℂ → ℂ) (r s : ℝ) (u z : ℂ) := undo h r (trial h s u z) / (s:ℂ)

theorem trial_real (h : ℂ → ℂ) (s β : ℝ) (z : ℂ) :
    trial h s β z = Quadratic.family β (h (scale s z)) := by
  rw [trial,Quadratic.family,rot_real];push_cast;rfl

theorem unit_small (hs : 0 < s) (lt : s < r) (hz : z ∈ closedBall (0:ℂ) 1) :
    scale s z ∈ ball 0 r := closedBall_subset_ball lt (scale_closed hs hz)

theorem Disc.center (a : Disc α r h) (hs : 0 < s) (lt : s < r) (hz : z ∈ closedBall (0:ℂ) 1) :
    trial h s α z ∈ h '' ball 0 r ∧ perturb h r s α z = rot α * z := by
  have v := unit_small hs lt hz
  have t := mul_mem (rot_norm α) v
  rw [perturb,trial_real,a.equation v,a.undo t]
  refine ⟨mem_image_of_mem _ t,?_⟩
  rw [Welding.scale,div_eq_iff (Complex.ofReal_ne_zero.mpr hs.ne')]
  ring

end Stability
end
end ANNS.ChapterIII.Dynamics
