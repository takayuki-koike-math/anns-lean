module

public import ANNSUedaBridge.SmoothHarmonic

/-! # ANNS III.3.11. All derivatives on the boundary by absolute convergence. -/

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


theorem harmonic_iter (α r : ℝ) (j k : ℕ) :
    iteratedDeriv k (harmonic α r j) =
      fun t => freq j ^ k * harmonic α r j t := by
  induction k with
  | zero => ext1 t; simp
  | succ k ih =>
    rw [iteratedDeriv_succ,ih]
    ext1 t
    rw [((harmonic_deriv α r j t).const_mul (freq j ^ k)).deriv,pow_succ,mul_assoc]

theorem harmonic_estimate (α : ℝ) (hr : 0 < r) (j k : ℕ) (t : ℝ) :
    ‖iteratedFDeriv ℝ k (harmonic α r j) t‖ =
      (2 * Real.pi)^k * ((j:ℝ)^k * r^j * ‖factors α j‖) := by
  have l : ‖freq j‖ = 2 * Real.pi * j := by
    rw [freq,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,harmonic_iter,norm_mul,norm_pow,l,
    harmonic,norm_mul,norm_pow,scale_rim hr (turn_mem _),mul_pow]
  ring

theorem smooth_evaluate (hr : 0 < r) (a : d ∈ space r) :
    ContDiff ℝ ∞ ((evaluate d.1 ∘ Welding.scale r) ∘ turn) := by
  apply contDiff_tsum (N:=⊤) (harmonic_smooth d.1 r)
    (v:=fun (k j : ℕ) => (2*Real.pi)^k * ((j:ℝ)^k * r^j * ‖factors d.1 j‖))
  · exact fun k _ => (space_moments hr d a k).mul_left _
  exact fun k j x _ => (harmonic_estimate d.1 hr j k x).le

end Stability
end
end ANNS.ChapterIII.Dynamics
