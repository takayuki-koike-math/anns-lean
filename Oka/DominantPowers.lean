module

public import Oka.MaximumSeparation

/-! A unique maximum of modulus greater than two makes the power sum uniformly
large locally, hence on a compact shell for every sufficiently high power. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Stein.Barrier
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
open AnalyticSheaf Transfer Cartan
variable {X : Type} [TopologicalSpace X]
variable {U W T : Opens X} {I J L : Type} {p : X}
variable {A : Functions X}
variable {d : ℕ} {K B : Set X}
variable [Fintype I] [Fintype J]


theorem estimate {r R : ℝ} (hr : 1 < r) (h : r < R) (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ z : I → ℂ, ∀ i, R ≤ ‖z i‖ →
      (∀ k, k ≠ i → ‖z k‖ ≤ r) → B ≤ ‖∑ l, z l ^ n‖ := by
  have hR : 1 < R := hr.trans h
  have hp : 0 < R := by linarith
  let c : ℝ := Fintype.card I
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ r / R by
      exact div_nonneg (by linarith) hp.le) ((div_lt_one hp).mpr h)).const_mul c
  have he : ∀ᶠ n : ℕ in atTop, c * (r/R)^n < 1/2 := ht.eventually
    (gt_mem_nhds (by simp))
  filter_upwards [he,(tendsto_pow_atTop_atTop_of_one_lt hR).eventually (eventually_ge_atTop (2*B))]
    with n hn hn' z i hi hk
  have hx : c*r^n ≤ R^n/2 := by
    rw [div_pow,← mul_div_assoc,div_lt_iff₀ (pow_pos hp _)] at hn
    linarith
  let t := Finset.univ.erase i
  have hsum : ‖∑ k ∈ t, z k ^ n‖ ≤ c*r^n := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _k ∈ t, r^n := Finset.sum_le_sum fun k hkt => by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hk _ (Finset.mem_erase.mp hkt).1) _
      _ ≤ c*r^n := by
        rw [Finset.sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by unfold c; exact_mod_cast t.card_le_univ)
          (pow_nonneg (by linarith) _)
  rw [← Finset.add_sum_erase Finset.univ (fun l => z l ^ n) (Finset.mem_univ i)]
  have hlow := norm_sub_norm_le (z i^n) (-(∑ k ∈ t, z k ^ n))
  rw [norm_neg,norm_pow,sub_neg_eq_add] at hlow
  apply le_trans _ hlow
  have hpow := pow_le_pow_left₀ hp.le hi n
  change 2*B ≤ R^n at hn'
  linarith

omit [Fintype J] in
theorem large {f : J → I → X → ℂ} (hf : ∀ j i, Continuous (f j i))
    (hk : IsCompact K)
    (h : ∀ x ∈ K, ∃ j i, 2 < ‖f j i x‖ ∧ ∀ l, l ≠ i → ‖f j l x‖ < ‖f j i x‖)
    (B : ℝ) : ∀ᶠ n : ℕ in atTop, ∀ x ∈ K, ∃ j, B ≤ ‖∑ i, f j i x ^ n‖ := by
  have hl (x : K) : ∃ U : Set X, IsOpen U ∧ x.val ∈ U ∧
      ∀ᶠ n : ℕ in atTop, ∀ y ∈ U, ∃ j, B ≤ ‖∑ i, f j i y ^ n‖ := by
    obtain ⟨j,i,hi,he⟩ := h x x.property
    have hd : ∀ᶠ r in 𝓝[<] (‖f j i x‖), ∀ l, l ≠ i → ‖f j l x‖ < r := by
      apply eventually_all.mpr
      intro l
      by_cases e : l = i
      · exact Eventually.of_forall (fun _ h => (h e).elim)
      · exact (eventually_mem_set.mpr (mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (he l e)))).mono
          fun _ hr _ => hr
    have hm : ∀ᶠ r in 𝓝[<] (‖f j i x‖), r < ‖f j i x‖ := self_mem_nhdsWithin
    have hm' : ∀ᶠ r in 𝓝[<] (‖f j i x‖), 2 < r := mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hi)
    obtain ⟨r,hr,hr',hr''⟩ := (hd.and (hm.and hm')).exists
    obtain ⟨R,hR,hR'⟩ := exists_between (show r < ‖f j i x‖ from hr')
    have hh : ∀ᶠ y in 𝓝 x.val, ∀ l, l ≠ i → ‖f j l y‖ ≤ r := by
      refine eventually_all.mpr (fun l => ?_)
      by_cases e : l = i
      · exact Eventually.of_forall (fun _ h => (h e).elim)
      · exact ((hf j l).norm.continuousAt.eventually (gt_mem_nhds (hr l e))).mono
          (fun _ h _ => le_of_lt h)
    obtain ⟨U,hu,ho,hx⟩ := mem_nhds_iff.mp (hh.and
      ((hf j i).norm.continuousAt.eventually (lt_mem_nhds hR')))
    refine ⟨U,ho,hx,?_⟩
    filter_upwards [estimate (I := I) (lt_trans (by norm_num) (show 2 < r from hr'')) hR B]
      with n hn y hy
    exact ⟨j,hn (fun l => f j l y) i (le_of_lt (hu hy).2) (hu hy).1⟩
  choose U ho hx hu using hl
  obtain ⟨s,hs⟩ := hk.elim_finite_subcover U ho
    (fun x h => mem_iUnion.mpr ⟨⟨x,h⟩,hx _⟩)
  filter_upwards [(eventually_all_finite s.finite_toSet).mpr (fun x _ => hu x)] with n hn x h
  obtain ⟨p,hp,hy⟩ := mem_iUnion₂.mp (hs h)
  exact hn p hp x hy

end Oka.Stein.Barrier
