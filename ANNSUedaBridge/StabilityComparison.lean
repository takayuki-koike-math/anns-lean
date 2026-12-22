module

public import ANNSUedaBridge.StabilityProduct

/-! # ANNS III.3.11. Removal of the small divisors in the coefficient inequality. -/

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
open SiegelMajorant Brjuno
variable {e : ℕ → ℝ} {K : ℝ} {i j k n N : ℕ}

variable {r t s ε : ℝ} {b : ℕ → ℝ}

def smoothCoeff (e b : ℕ → ℝ) (n : ℕ) := b n / deltaSequence e n

theorem Spaced.majorant (h : Spaced e K) (hb : ∀ j, 0 ≤ b j) (hε : 0 ≤ ε)
    (a : e (n-1) * b n ≤ ε * coefficientSum b n) (hn : 2 ≤ n) :
    smoothCoeff e b n ≤ ε * coefficientSum (smoothCoeff e b) n := by
  have d := deltaSequence_pos e (fun _ => h.divisor)
  have f := coefficient_majorant_step e b (smoothCoeff e b) (fun _ => h.divisor)
    (fun j _ => hb j) (fun j _ => div_nonneg (hb j) (d j).le) n hn
    (fun j _ _ => le_of_eq (div_mul_cancel₀ (b j) (d j).ne').symm)
  rw [smoothCoeff,div_le_iff₀ (d n)]
  apply le_of_mul_le_mul_left _ (h.divisor (by omega : 0 < n-1))
  exact a.trans ((mul_le_mul_of_nonneg_left f hε).trans_eq (by ring))

theorem rescale (b : ℕ → ℝ) (t : ℝ) (n : ℕ) :
    coefficientSum b n * t ^ n =
    coefficientSum (fun j => b j * t ^ j) n := by
  rw [coefficientSum,coefficientSum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro xs hx
  rw [coefficient_vertex_mul,comparison_vertex_power,
    ((coefficient_mem_partitions _ _).mp hx).2.1]

end Stability
end
end ANNS.ChapterIII.Dynamics
