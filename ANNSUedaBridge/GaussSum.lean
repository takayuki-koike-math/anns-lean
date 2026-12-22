module

public import ANNSUedaBridge.GaussWeights

/-! # ANNS III.3.12. A finite-sum inequality including the terminal radius. -/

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
namespace Renormalization
open GenContFract Brjuno ANNS.ChapterIII.SmallCycles
variable {θ x A r s C : ℝ} {n m i j N : ℕ}


def term (θ : ℝ) (n : ℕ) := beta θ n * Real.log (alpha θ n)⁻¹

theorem inv_large (θ : ℝ) (h : Irrational θ) (n : ℕ) : 1 < (alpha θ n)⁻¹ :=
  (one_lt_inv₀ (alpha_pos h n)).mpr (alpha_lt θ _)

theorem term_nonneg (h : Irrational θ) (n : ℕ) : 0 ≤ term θ n :=
  mul_nonneg (beta_pos h n).le (Real.log_nonneg (inv_large θ h n).le)

/-- A radius can be chosen separately at each finite stage. There is no
assumption about a lower bound on the last radius. -/
theorem gauss_partial (h : Irrational θ) (d : Good (rot θ) r)
    (g : ∀ x r : ℝ, 0 < x → x < 1 → Good (rot x) r →
      ∃ s : ℝ, Good (rot (Int.fract (x⁻¹:ℝ) : ℝ)) s ∧
        Real.log x⁻¹ ≤ -Real.log r + x * Real.log s + C) (n : ℕ) :
    ∃ s, Good (rot (alpha θ n)) s ∧
      ∑ i ∈ Finset.range n, term θ i ≤
        -Real.log r + beta θ n * Real.log s + C * ∑ i ∈ Finset.range n, beta θ i := by
  induction n with
  | zero =>
    rw [alpha_zero,rot_fract]
    exact ⟨r,d,by simp [beta_zero]⟩
  | succ n ih =>
    obtain ⟨u,p,b⟩ := ih
    obtain ⟨s,q,t⟩ := g _ _ (alpha_pos h n) (alpha_lt _ _) p
    refine ⟨s,q,?_⟩
    rw [Finset.sum_range_succ,Finset.sum_range_succ,beta_rec h,term]
    linarith only [b,mul_le_mul_of_nonneg_left t (beta_pos h n).le]

end Renormalization
end
end ANNS.ChapterIII.Dynamics
