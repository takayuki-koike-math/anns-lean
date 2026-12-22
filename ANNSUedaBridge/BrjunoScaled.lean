module

public import ANNSUedaBridge.BrjunoGrowth

/-! # ANNS III.3.12. General power series majorant with Brjuno divisors. -/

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
open SiegelMajorant
variable {e : ℕ → ℝ} {q r : ℝ} {k n m i j N : ℕ}


variable {Q : ℕ → ℝ}


open Schroeder
variable {R M : ℝ} {a b : ℕ → ℂ} {μ : ℂ} {f : ℂ → ℂ}

theorem general_bound (h : Returns e Q) (hb : Condition Q) (hR : 0 < R) (hM : 0 < M)
    {c : ℕ → ℝ} (hc : ∀ j : ℕ, 0 < j → 0 ≤ c j) (hc1 : c 1 = 1)
    (ha : ∀ k : ℕ, 2 ≤ k → e (k - 1) * c k ≤ weightedCoefficientSum R M c k)
    (n : ℕ) (hn : 0 < n) :
    c n ≤ (8 * growth Q * max 1 (max R M)) ^ n := by
  let K := max 1 (max R M)
  have u : 1 ≤ K := le_max_left _ _
  have v : 0 < K := zero_lt_one.trans_le u
  have t := scaledMagnitude_recurrence e c R M K hR.le hM.le v
    ((le_max_left R M).trans (le_max_right _ _))
    ((le_max_right R M).trans (le_max_right _ _)) hc ha
  have d : ∀ j : ℕ, 0 < j → 0 ≤ scaledMagnitude K c j := by
    intro j hj
    have := hc j hj
    unfold scaledMagnitude
    positivity
  have e1 : scaledMagnitude K c 1 = 1 := by
    rw [scaledMagnitude,hc1,mul_one,pow_one,mul_one_div,div_self v.ne']
  rw [mul_pow]
  refine (le_mul_of_one_le_left (hc n hn) u).trans ?_
  rw [← scaledMagnitude_cancel K v c n]
  exact mul_le_mul_of_nonneg_right (normalized_bound h hb d e1 t n hn) (pow_nonneg v.le _)

end Brjuno
end
end ANNS.ChapterIII.Dynamics
