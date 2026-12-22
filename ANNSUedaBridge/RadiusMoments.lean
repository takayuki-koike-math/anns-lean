module

public import ANNSUedaBridge.RadiusStrong

/-! # ANNS III.3.11. Absolute summability of every moment and strong proximity of boundary coefficients. -/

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


theorem space_moments (hr : 0 < r) (d : Data) (a : d ∈ space r) (k : ℕ) :
    Summable (fun j : ℕ => (j:ℝ)^k * r^j * ‖factors d.1 j‖) := by
  have w := (row_sum (d.2 k)).summable
  simpa only [space_coordinate hr d a,moment_norm _ hr] using w

theorem space_distance (hr : 0 < r) (d e : Data) (a : d ∈ space r) (b : e ∈ space r) :
    HasSum (fun j => r^j * ‖factors d.1 j - factors e.1 j‖) ‖d.2 0 - e.2 0‖ := by
  have w := row_sum (d.2 0 - e.2 0)
  refine w.congr_fun ?_
  intro j
  symm
  change ‖d.2 0 j - e.2 0 j‖ = _
  rw [space_coordinate hr d a,space_coordinate hr e b,moment,moment,← mul_sub,
    norm_mul,pow_zero,one_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hr.le]

end Stability
end
end ANNS.ChapterIII.Dynamics
