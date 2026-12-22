module

public import ANNSUedaBridge.TransferGeometric

/-! # ANNS III.3.12. An exponential lower bound on every small divisor. -/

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
namespace Transfer
variable {r s R K δ : ℝ} {a b c z w μ ζ : ℂ} {f g : ℂ → ℂ} {m n q : ℕ}


/-- If every partial geometric sum, multiplied by M, has norm ≤ K, then
M ≤ K |ζ − 1|. This includes the case ζ = 1. -/
theorem geometric_lower {M : ℝ} (hp : 0 ≤ M)
    (h : ∀ n : ℕ, ‖∑ i ∈ Finset.range n, ζ^i‖ * M ≤ K) :
    M ≤ K * ‖ζ - 1‖ := by
  let S : ℕ → ℂ := fun n => ∑ i ∈ Finset.range n, ζ^i
  have hs (n : ℕ) : ‖1 - ζ^n‖ * M ≤ K * ‖ζ-1‖ := by
    rw [norm_sub_rev,← geom_sum_mul,norm_mul,mul_right_comm]
    exact mul_le_mul_of_nonneg_right (h _) (norm_nonneg _)
  by_contra! h'
  obtain ⟨n,hn⟩ := exists_nat_gt (K / (M - K * ‖ζ-1‖))
  have hl (m : ℕ) : m * (M - K * ‖ζ-1‖) ≤ (S m).re * M := by
    induction m with
    | zero => simp [S]
    | succ m ih =>
      have t := (mul_le_mul_of_nonneg_right (Complex.re_le_norm (1 - ζ^m)) hp).trans (hs m)
      rw [Complex.sub_re,Complex.one_re] at t
      rw [show S (m+1) = S m + ζ^m from Finset.sum_range_succ _ _,Complex.add_re,Nat.cast_succ]
      linarith only [ih,t]
  exact ((div_lt_iff₀ (sub_pos.mpr h')).mp hn).not_ge ((hl n).trans
    ((mul_le_mul_of_nonneg_right (Complex.re_le_norm _) hp).trans (h n)))

theorem power_bound (hu : ‖μ‖ = 1)
    (h : ∀ f, BoundedGerm μ f → Confined f r (1/4)) (hq : 0 < q)
    (hz : z ∈ ball 0 r) : ‖z‖^(q+1) ≤ 1/4 * ‖μ^q - 1‖ :=
  geometric_lower (by positivity) (variation_bound hu h hq hz)

theorem exponential_gap (hu : ‖μ‖ = 1) (hg : Linearizing (fun z => μ*z + z^2) μ g) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∀ q : ℕ, 0 < q → t^q ≤ ‖μ^q-1‖ := by
  obtain ⟨r,hp,hs,h⟩ := common_radius hu hg
  have ht := half_pos hp
  have h₁ : r/2 < 1 := (half_lt_self hp).trans_le hs
  refine ⟨(r/2)^2,by positivity,pow_lt_one₀ ht.le h₁ (by decide),?_⟩
  intro q hq
  have ht' : ‖((r/2:ℝ) : ℂ)‖ = r/2 := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
  have t := power_bound hu h hq (mem_ball_zero_iff.mpr (ht'.trans_lt (half_lt_self hp)))
  rw [ht'] at t
  rw [← pow_mul]
  exact (pow_le_pow_of_le_one ht.le h₁.le (show q+1 ≤ 2*q by omega)).trans
    (t.trans (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)))

end Transfer
end
end ANNS.ChapterIII.Dynamics
