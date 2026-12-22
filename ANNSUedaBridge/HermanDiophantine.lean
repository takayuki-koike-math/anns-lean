module

public import ANNSUedaBridge.HermanQuotient

/-! # ANNS III.3.11. All Diophantine numbers satisfy the Herman arithmetic test. -/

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
namespace Herman
open Brjuno Renormalization
variable {θ x y z r t A B C L : ℝ} {m n i j k : ℕ}
variable {a : ℕ → ℕ} {u : ℕ → ℝ}
open ANNS.ChapterI
variable {v : ℕ → ℝ}

theorem quotient_large (h : Irrational θ) (p : 1 ≤ C) (d : ∀ i, cost θ i ≤ C * size θ i)
    (m : ℕ) (A : ℝ) : ∃ n, A ≤ quotient θ m n := by
  obtain ⟨k,hk⟩ := exists_nat_gt (8*C)
  have l := quotient_pos h m p hk.le
  have w (i : ℕ) : (17/16:ℝ)^i * quotient θ m k ≤ quotient θ m (k+2*i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ',mul_assoc,show k+2*(i+1) = k+2*i+2 by omega]
      exact (mul_le_mul_of_nonneg_left ih (by norm_num)).trans
        (quotient_pair h p d m (by push_cast; linarith))
  obtain ⟨i,hi⟩ := pow_unbounded_of_one_lt (A / quotient θ m k) (by norm_num : (1:ℝ)<17/16)
  exact ⟨_,((div_lt_iff₀ l).mp hi).le.trans (w i)⟩

end Herman

open Herman

/-- Left inclusion in the arithmetic comparison of (255) with [Y3]. -/
theorem isHerman_of_diophantine {θ : ℝ} (d : ANNS.ChapterI.Diophantine θ) : IsHerman θ := by
  have h := d.irrational
  have b := isBrjuno_of_diophantine d
  obtain ⟨C,p,w⟩ := size_control d
  refine ⟨h,b,?_⟩
  intro m
  obtain ⟨k,hk⟩ := quotient_large h p w m (8*C)
  exact ⟨k,(phi_control h b p w _).trans ((le_div_iff₀ (size_pos h _)).mp hk)⟩

end
end ANNS.ChapterIII.Dynamics
