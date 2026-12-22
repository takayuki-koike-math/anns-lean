module

public import ANNSUedaBridge.RadiusMoments

/-! # ANNS III.3.11. Extend the normalized series to its circle using the l1 data. -/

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


def evaluate (α : ℝ) (z : ℂ) : ℂ := ∑' j : ℕ, z^j * factors α j

theorem Available.evaluate_powers (a : Available α r) :
    HasFPowerSeriesOnBall (evaluate α) (normal α) 0 (ENNReal.ofReal r) := by
  apply a.canonical.powers.congr
  rw [eball_ofReal]
  exact fun _ hz => (a.canonical.sum hz).tsum_eq.symm

theorem Available.linearizing (a : Available α r) :
    Linearizing (Quadratic.family α) (rot α) (evaluate α) := by
  apply (analytic_iff (polynomial α) (Quadratic.zero α) (Quadratic.first α)
    a.evaluate_powers.hasFPowerSeriesAt).mpr
  rw [normal_coeff]
  exact factors_graph a.irrational

theorem space_absolute (hr : 0 < r) (a : d ∈ space r) :
    Summable (fun j : ℕ => r^j * ‖factors d.1 j‖) := by
  simpa only [pow_zero,one_mul] using space_moments hr d a 0

theorem evaluate_bound (α : ℝ) (hz : z ∈ closedBall (0:ℂ) r) (j : ℕ) :
    ‖z^j * factors α j‖ ≤ r^j * ‖factors α j‖ := by
  rw [norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp hz) _)
    (norm_nonneg _)

theorem continuous_evaluate (hr : 0 < r) (a : d ∈ space r) :
    ContinuousOn (evaluate d.1) (closedBall 0 r) :=
  continuousOn_tsum (f:=fun j z => z^j * factors d.1 j)
    (fun _ => by fun_prop) (space_absolute hr a) (fun _ _ u => evaluate_bound _ u _)

end Stability
end
end ANNS.ChapterIII.Dynamics
