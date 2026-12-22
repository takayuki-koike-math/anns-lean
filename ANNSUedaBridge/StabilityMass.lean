module

public import ANNSUedaBridge.StabilityComparison

/-! # ANNS III.3.11. Majorant series at radii arbitrarily close to one. -/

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

theorem geometric (hs : 0 ≤ s) (hs' : s < 1) (n : ℕ) :
    (∑ r ∈ Finset.range n, s^(r+2)) ≤ 1 / (1-s) := by
  induction n with
  | zero => simp only [Finset.range_zero,Finset.sum_empty]; exact div_nonneg zero_le_one (by linarith)
  | succ n ih =>
    rw [Finset.sum_range_succ']
    simp only [show ∀ i : ℕ, i+1+2=i+2+1 by omega, pow_succ s (_+2),← Finset.sum_mul]
    refine (add_le_add (mul_le_mul_of_nonneg_right ih hs)
      (pow_le_one₀ hs hs'.le (n:=0+2))).trans ?_
    have h : 0 < 1 - s := by linarith
    apply le_of_eq
    field_simp
    ring

theorem coeff_pos (hb : ∀ j, 0 ≤ b j) (n : ℕ) : 0 ≤ coefficientSum b n :=
  Finset.sum_nonneg (fun _ _ => spine_vertex_nonneg _ _ (fun j _ => hb j))

theorem mass (hb : ∀ j, 0 ≤ b j) (b0 : b 0 = 0) (b1 : b 1 ≤ t)
    (ht : 0 ≤ t) (hε : 0 ≤ ε) (hs : s < 1) (w : t + ε * (1 / (1-s)) ≤ s)
    (a : ∀ n, 2 ≤ n → b n ≤ ε * coefficientSum b n) (N : ℕ) :
    (∑ j ∈ Finset.range N, b j) ≤ s := by
  have h : 0 ≤ s := by
    have := mul_nonneg hε (div_nonneg zero_le_one (sub_nonneg.mpr hs.le))
    linarith
  induction N with
  | zero => simpa using h
  | succ n ih =>
    calc
      _ ≤ ∑ k ∈ Finset.range (n+1), ((if k=1 then t else 0) + ε * coefficientSum b k) := by
        apply Finset.sum_le_sum
        intro k _
        have u := mul_nonneg hε (coeff_pos hb k)
        by_cases hk : 2 ≤ k
        · exact (a k hk).trans (le_add_of_nonneg_left (by split <;> first | assumption | exact le_rfl))
        interval_cases k
        · simp only [zero_ne_one,ite_false,zero_add,b0];exact u
        simp only [ite_true]
        exact b1.trans (le_add_of_nonneg_right u)
      _ ≤ t + ε * (1 / (1-s)) := by
        rw [Finset.sum_add_distrib,← Finset.mul_sum]
        apply add_le_add
        · rw [Finset.sum_ite_eq']
          split <;> first | assumption | exact le_rfl
        apply mul_le_mul_of_nonneg_left _ hε
        refine (comparison_compositions_le b hb n).trans (le_trans ?_ (geometric h hs (n+1)))
        exact Finset.sum_le_sum fun _ _ => pow_le_pow_left₀
          (Finset.sum_nonneg fun j _ => hb j) ih _
      _ ≤ s := w

end Stability
end
end ANNS.ChapterIII.Dynamics
