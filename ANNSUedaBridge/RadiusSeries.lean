module

public import ANNSUedaBridge.StabilityApproach

/-! # ANNS III.3.11. Parameters in the formal Schroeder recursion. -/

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


def poly (α : ℝ) : Series := (Quadratic.analytic α).choose

theorem polynomial (α : ℝ) : HasFPowerSeriesAt (Quadratic.family α) (poly α) 0 :=
  (Quadratic.analytic α).choose_spec

theorem poly_high (α β : ℝ) (hn : 2 ≤ n) : (poly α).coeff n = (poly β).coeff n := by
  have f := (polynomial α).sub (polynomial β)
  have l := (polynomial_hol α (closedBall 0 1)).sub (polynomial_hol β _)
  have t : ‖(poly α).coeff n - (poly β).coeff n‖ ≤ 0 := by
    apply coeff_perturbation (u:=rot α - rot β) f l _ n hn
    intro z _
    simp only [Pi.sub_apply,Quadratic.family]
    rw [show rot α * z + z^2 - (rot β*z + z^2) - (rot α - rot β)*z = 0 by ring]
    exact norm_zero.le
  exact sub_eq_zero.mp (norm_le_zero_iff.mp t)

theorem rotation_cont : Continuous (fun α : ℝ => rot α) := by
  simp only [rot_real]
  fun_prop

theorem poly_cont (n : ℕ) : Continuous (fun α : ℝ => (poly α).coeff n) := by
  by_cases t : 2 ≤ n
  · exact continuous_const.congr (fun α => poly_high 0 α t)
  interval_cases n
  · exact continuous_const.congr (fun α => ((exponent (polynomial α)).1.trans (Quadratic.zero α)).symm)
  exact rotation_cont.congr (fun α => ((exponent (polynomial α)).2.trans (Quadratic.first α)).symm)

end Stability
end
end ANNS.ChapterIII.Dynamics
