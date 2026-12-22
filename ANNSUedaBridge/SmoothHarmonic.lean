module

public import ANNSUedaBridge.SmoothDistance

/-! # ANNS III.3.11. The boundary modes and their derivatives. -/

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


open Complex (I)
def freq (j : ℕ) : ℂ := (↑(2 * Real.pi * (j:ℝ)) : ℂ) * I

def harmonic (α r : ℝ) (j : ℕ) (t : ℝ) : ℂ :=
  Welding.scale r (turn t) ^ j * factors α j

theorem harmonic_eq (α r : ℝ) (j : ℕ) :
    harmonic α r j = fun t : ℝ =>
      Complex.exp (↑(2 * Real.pi * (j:ℝ) * t) * I) * ((r:ℂ)^j * factors α j) := by
  ext1 t
  rw [harmonic,Welding.scale,mul_pow,turn,rot_real,← Complex.exp_natCast_mul]
  have w : (j:ℂ) * (↑(2 * Real.pi * t) * I) = ↑(2 * Real.pi * (j:ℝ) * t) * I := by
    push_cast
    ring
  rw [w]
  ring

theorem harmonic_deriv (α r : ℝ) (j : ℕ) (t : ℝ) :
    HasDerivAt (harmonic α r j) (freq j * harmonic α r j t) t := by
  have k := (((hasDerivAt_id' t).const_mul (2 * Real.pi * (j:ℝ))).ofReal_comp.mul_const I).cexp
  rw [harmonic_eq]
  convert k.mul_const ((r:ℂ)^j * factors α j) using 1
  unfold freq
  rw [mul_one]
  ring

theorem harmonic_smooth (α r : ℝ) (j : ℕ) : ContDiff ℝ ∞ (harmonic α r j) := by
  exact ((contDiff_const.mul turn_smooth).pow j).mul contDiff_const

end Stability
end
end ANNS.ChapterIII.Dynamics
