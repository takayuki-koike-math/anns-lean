module

public import ANNSUedaBridge.BrjunoExponential

/-! # ANNS III.3.11. Diophantine lower bounds control successive denominators. -/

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

namespace Brjuno
open Schroeder SmallCycles
variable {θ : ℝ} {k n m i j N : ℕ}

variable {C τ : ℝ}

theorem polynomial (h : Irrational θ)
    (hc : 0 < C) (b : ∀ n : ℕ, 0 < n → ∀ m : ℤ, C / (n:ℝ)^τ ≤ |n*θ - m|) (n : ℕ) :
    denoms θ (n+1) ≤ denoms θ n ^ τ / C := by
  obtain ⟨p,q,hp,hq⟩ := integral h n
  have hv : 0 < (q:ℝ) := hq ▸ den_pos θ n
  have hqi : 0 < q := by exact_mod_cast hv
  have ht : (q.toNat : ℝ) = q := by exact_mod_cast Int.toNat_of_nonneg hqi.le
  have t := b q.toNat (by omega) p
  rw [ht,← hq,← hp] at t
  have e := t.trans (return_bound h n)
  rw [div_le_div_iff₀ (Real.rpow_pos_of_pos (den_pos θ n) τ) (den_pos θ _),one_mul,mul_comm] at e
  exact (le_div_iff₀ hc).mpr e

theorem log_step (h : Irrational θ)
    (hc : 0 < C) (b : ∀ n : ℕ, 0 < n → ∀ m : ℤ, C / (n:ℝ)^τ ≤ |n*θ - m|) (n : ℕ) :
    Real.log (denoms θ (n+1)) ≤ τ * Real.log (denoms θ n) - Real.log C := by
  have t := Real.log_le_log (den_pos θ _) (polynomial h hc b n)
  rwa [Real.log_div (Real.rpow_pos_of_pos (den_pos θ n) τ).ne' hc.ne',
    Real.log_rpow (den_pos θ n)] at t

end Brjuno
end
end ANNS.ChapterIII.Dynamics
