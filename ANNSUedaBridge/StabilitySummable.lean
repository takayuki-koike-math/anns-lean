module

public import ANNSUedaBridge.StabilityMass

/-! # ANNS III.3.11. Arbitrarily small loss of the radius in the presence of tame divisors. -/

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

theorem Spaced.sums (h : Spaced e K)
    (hb : ∀ j, 0 ≤ b j) (b0 : b 0 = 0) (b1 : b 1 = 1)
    (hr : 0 ≤ r) (hε : 0 ≤ ε) (hs : s < 1) (w : loss K * r + ε * (1 / (1-s)) ≤ s)
    (a : ∀ n, 2 ≤ n → e (n-1) * b n ≤ ε * coefficientSum b n) :
    Summable (fun j => b j * r ^ j) ∧ (∑' j, b j * r ^ j) ≤ s := by
  have d := deltaSequence_pos e (fun _ => h.divisor)
  let t := loss K * r
  have ht := mul_nonneg (loss_pos K).le hr
  let c := fun j => smoothCoeff e b j * t^j
  have u : ∀ j, 0 ≤ c j :=
    fun j => mul_nonneg (div_nonneg (hb j) (d j).le) (pow_nonneg ht j)
  have A : ∀ n, 2 ≤ n → c n ≤ ε * coefficientSum c n := by
    intro n hn
    have i := mul_le_mul_of_nonneg_right (h.majorant hb hε (a n hn) hn) (pow_nonneg ht n)
    rwa [mul_assoc,rescale] at i
  have p := mass u (by simp [c,smoothCoeff,b0])
    (by simp [c,smoothCoeff,b1,deltaSequence_one,t] : c 1 ≤ loss K*r) ht hε hs w A
  have g : ∀ N, ∑ j ∈ Finset.range N, b j * r ^ j ≤ s := by
    intro N
    refine (Finset.sum_le_sum ?_).trans (p N)
    intro j _
    obtain rfl|hj := j.eq_zero_or_pos
    · simpa [b0] using u 0
    have v : b j ≤ smoothCoeff e b j * loss K ^ j := by
      calc
        _ = smoothCoeff e b j * deltaSequence e j := (div_mul_cancel₀ _ (d j).ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (h.delta hj) (div_nonneg (hb j) (d j).le)
    unfold c t
    rw [mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right v (pow_nonneg hr j)
  have z : Summable (fun j => b j * r ^ j) :=
    summable_of_sum_range_le (fun j => mul_nonneg (hb j) (pow_nonneg hr j)) g
  exact ⟨z,le_of_tendsto z.hasSum.tendsto_sum_nat (Eventually.of_forall g)⟩

end Stability
end
end ANNS.ChapterIII.Dynamics
