module

public import ANNS.ChapterIII.FiberRate

/-! # ANNS III.2.206–208. Uniform geometric lower bounds, subsequences and exact radii -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion.Rate

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5600
open Set Function Filter Topology
open scoped Real Topology
variable {d f : ℕ → ℝ} {C D a b c : ℝ} {n : ℕ}

theorem Data.subsequence (h : Data d) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ (∀ n, 0 < k n) ∧
      Tendsto (root d ∘ k) atTop (𝓝 (alpha d)) := by
  obtain ⟨u,h₁,h₂⟩ := exists_seq_tendsto_liminf h.above.isCoboundedUnder_ge h.below
  obtain ⟨v,hv,k⟩ := strictMono_subseq_of_tendsto_atTop h₂
  refine ⟨fun n => u (v (n+1)),fun i j e => k (Nat.succ_lt_succ e),?_,
    (h₁.comp hv.tendsto_atTop).comp (tendsto_add_atTop_nat 1)⟩
  exact fun n => (Nat.succ_pos n).trans_le (k.id_le _)

theorem Data.lower (h : Data d) (p : 0 < b) (hb : b < alpha d) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → C * b^n ≤ d n := by
  obtain ⟨N,e⟩ := eventually_atTop.mp (h.eventual p hb)
  have k (m : ℕ) : ∃ C : ℝ, 0 < C ∧ C ≤ 1 ∧ ∀ n, 0 < n → n ≤ m → C * b^n ≤ d n := by
    induction m with
    | zero => exact ⟨1,zero_lt_one,le_rfl,fun _ hn q => (hn.not_ge q).elim⟩
    | succ m ih =>
      obtain ⟨C,hC,dC,t⟩ := ih
      have hm := h.pos (m+1) (Nat.succ_pos _)
      refine ⟨min C (d (m+1) / b^(m+1)),lt_min hC (by positivity),
        (min_le_left _ _).trans dC,?_⟩
      intro n hn en
      rcases en.eq_or_lt with rfl|w
      · exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans
        (t n hn (Nat.le_of_lt_succ w))
  obtain ⟨C,hC,l,t⟩ := k N
  refine ⟨C,hC,?_⟩
  intro n hn
  rcases le_total n N with w|w
  · exact t n hn w
  exact (mul_le_of_le_one_left (by positivity) l).trans (e n w).le

theorem Data.lower_le (h : Data d) (hc : 0 < C) (p : 0 < b)
    (e : ∀ n : ℕ, 0 < n → C * b^n ≤ d n) : b ≤ alpha d := by
  obtain ⟨k,hk,hp,t⟩ := h.subsequence
  have z := ((root_const hc).comp hk.tendsto_atTop).mul_const b
  rw [one_mul] at z
  refine le_of_tendsto_of_tendsto z t (Eventually.of_forall fun n => ?_)
  have hn := hp n
  have m := Real.rpow_le_rpow (mul_pos hc (pow_pos p (k n))).le (e _ hn)
    (by positivity : 0 ≤ (k n:ℝ)⁻¹)
  rw [Real.mul_rpow hc.le (by positivity),Real.pow_rpow_inv_natCast p.le hn.ne'] at m
  exact m

theorem Data.positive_iff (h : Data d) :
    0 < alpha d ↔ ∃ C b : ℝ, 0 < C ∧ 0 < b ∧ ∀ n : ℕ, 0 < n → C * Real.exp (-b*n) ≤ d n := by
  constructor
  · intro ht
    obtain ⟨a,ha,k⟩ := exists_between ht
    obtain ⟨C,hC,e⟩ := h.lower ha k
    refine ⟨C,-Real.log a,hC,neg_pos.mpr (Real.log_neg ha (k.trans_le h.le_one)),?_⟩
    intro n hn
    rw [neg_neg,mul_comm (Real.log a),Real.exp_natCast_mul,Real.exp_log ha]
    exact e n hn
  rintro ⟨C,b,hC,_,e⟩
  apply (Real.exp_pos (-b)).trans_le
  refine h.lower_le hC (Real.exp_pos _) ?_
  intro n hn
  rw [← Real.exp_natCast_mul,mul_comm (n:ℝ)]
  exact e n hn

end ANNS.ChapterIII.FiberExpansion.Rate

