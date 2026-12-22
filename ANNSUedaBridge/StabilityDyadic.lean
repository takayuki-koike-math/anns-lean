module

public import ANNSUedaBridge.BrjunoDisc

/-! # ANNS III.3.11. The separation bound with a free small-divisor parameter. -/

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


/-- The parameter K will be taken large. The modulus of the perturbation
is included in the denominator of e. -/
structure Spaced (e : ℕ → ℝ) (K : ℝ) : Prop where
  one : 1 ≤ K
  sub : ∀ p k : ℕ, k < p → 0 < k → e (p-k) ≤ e p + e k
  gap : ∀ j : ℕ, 0 < j → K^2 ≤ e j * (j:ℝ)^2

theorem Spaced.pos (h : Spaced e K) : 0 < K := zero_lt_one.trans_le h.one

theorem Spaced.divisor (h : Spaced e K) (hj : 0 < j) : 0 < e j :=
  pos_of_mul_pos_left ((pow_pos h.pos 2).trans_le (h.gap j hj)) (sq_nonneg _)

def size (K : ℝ) (i : ℕ) := K * 2^i
def test (e : ℕ → ℝ) (K : ℝ) (i j : ℕ) := e j * 4^i / size K i

theorem size_pos (h : 0 < K) (i : ℕ) : 0 < size K i := by unfold size; positivity

theorem Spaced.scale (h : Spaced e K) (i : ℕ) : Scale (test e K i) (size K i) := by
  have hp := size_pos h.pos i
  refine ⟨hp,?_,?_⟩
  · intro p k a b
    unfold test
    rw [← add_div,← add_mul]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (h.sub p k a b) (by positivity)) hp.le
  intro j hj u
  apply div_le_div_of_nonneg_right _ hp.le
  have v := pow_le_pow_left₀ (by positivity) u 2
  rw [mul_pow,size,mul_pow,← pow_mul,mul_comm i, pow_mul,show (2:ℝ)^2 = 4 by norm_num] at v
  have g := mul_le_mul_of_nonneg_right (h.gap j hj) (show (0:ℝ) ≤ 4^i by positivity)
  apply le_of_mul_le_mul_right _ (show 0 < (j:ℝ)^2 by positivity)
  nlinarith only [v.trans g,sq_nonneg (j:ℝ)]

end Stability
end
end ANNS.ChapterIII.Dynamics
