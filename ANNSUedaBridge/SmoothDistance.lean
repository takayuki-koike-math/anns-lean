module

public import ANNSUedaBridge.SmoothRadius

/-! # ANNS III.3.11. Uniform closeness on the whole closed disk. -/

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


theorem series_evaluate (hr : 0 < r) (a : d ∈ space r) (hz : z ∈ closedBall (0:ℂ) r) :
    HasSum (fun j => z^j * factors d.1 j) (evaluate d.1 z) :=
  (Summable.of_norm_bounded (space_absolute hr a) (evaluate_bound _ hz)).hasSum

theorem evaluate_distance (hr : 0 < r) (a : d ∈ space r) (b : e ∈ space r)
    (hz : z ∈ closedBall (0:ℂ) r) :
    ‖evaluate d.1 z - evaluate e.1 z‖ ≤ ‖d.2 0 - e.2 0‖ := by
  have l := (series_evaluate hr a hz).sub (series_evaluate hr b hz)
  apply l.norm_le_of_bounded (space_distance hr d e a b)
  intro j
  rw [← mul_sub,norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp hz) j) (norm_nonneg _)

theorem Disc.close (v : Disc α t h) (hr : 0 < r) (ht : r < t)
    (a : d ∈ space r) (hz : z ∈ closedBall (0:ℂ) r) :
    ‖evaluate d.1 z - h z‖ ≤ ‖d.2 0 - row α r 0‖ := by
  have w : evaluate α z = h z := (v.sum (closedBall_subset_ball ht hz)).tsum_eq
  rw [← w]
  have m : data r α ∈ space r := in_space (α:=α) ⟨h,v⟩ ht
  have u := evaluate_distance (z:=z) hr a m hz
  simp only [data] at u
  exact u

end Stability
end
end ANNS.ChapterIII.Dynamics
