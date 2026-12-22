module

public import ANNSUedaBridge.RadiusContinuity
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Calculus.SmoothSeries

/-! # ANNS III.3.11. A countable family of boundary coefficient norms. -/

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

abbrev Row := lp (fun _ : ℕ => ℂ) 1
abbrev Table := ℕ → Row
abbrev Data := ℝ × Table

def moment (α r : ℝ) (i j : ℕ) : ℂ := (j:ℂ)^i * (r:ℂ)^j * factors α j
def entry (α r : ℝ) (i j : ℕ) : Row := lp.single 1 j (moment α r i j)
def row (α r : ℝ) (i : ℕ) : Row := ∑' j, entry α r i j
def data (r α : ℝ) : Data := (α,row α r)

theorem row_sum (x : Row) : HasSum (fun j => ‖x j‖) ‖x‖ := by
  have h := ((lp.memℓp x).summable (by simp)).hasSum
  simpa [lp.norm_eq_tsum_rpow (by simp : 0 < (1:ENNReal).toReal)] using h

theorem moment_norm (α : ℝ) (hr : 0 < r) (i j : ℕ) :
    ‖moment α r i j‖ = (j:ℝ)^i * r^j * ‖factors α j‖ := by
  simp [moment,norm_pow,Real.norm_of_nonneg hr.le]

theorem entry_norm (α r : ℝ) (i j : ℕ) : ‖entry α r i j‖ = ‖moment α r i j‖ :=
  lp.norm_single (by simp) _ _

theorem moment_continuous (h : Irrational α) (r : ℝ) (i j : ℕ) :
    ContinuousAt (fun β => moment β r i j) α :=
  continuousAt_const.mul (factors_continuous h j)

theorem entry_continuous (h : Irrational α) (r : ℝ) (i j : ℕ) :
    ContinuousAt (fun β => entry β r i j) α :=
  (lp.singleContinuousLinearMap ℂ (fun _ : ℕ => ℂ) 1 j).continuous.continuousAt.comp
    (moment_continuous h r i j)

end Stability
end
end ANNS.ChapterIII.Dynamics
