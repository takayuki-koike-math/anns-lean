module

public import Oka.WeakStalk
public import Oka.PowerSums

/-! Quantitative vanishing over the branch set, detected by the first n traces. -/

@[expose] public section
noncomputable section
open Set Filter Polynomial
open scoped Topology ContDiff Classical
namespace Oka.Weak
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open Second FiniteMap
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

variable {p : V} {I : Type} [Fintype I]

omit [NormedSpace ℂ V] in
theorem uniform_powers {d : V → ℂ} (hd : ContinuousAt d p) (hp : d p = 0)
    (A : I → V → ℝ → Prop)
    (h : ∀ i, ∃ (m : ℕ) (K : ℝ), 0 < m ∧ 0 ≤ K ∧
      ∀ᶠ x in 𝓝 p, ∀ r, 0 ≤ r → A i x r → r^m ≤ K * ‖d x‖) :
    ∃ (m : ℕ) (K : ℝ), 0 < m ∧ 0 ≤ K ∧
      ∀ᶠ x in 𝓝 p, ∀ i r, 0 ≤ r → A i x r → r^m ≤ K * ‖d x‖ := by
  choose m K hm hK he using h
  let C := ∑ i, K i
  let N := (∑ i, m i) + 1
  have hsmall : ∀ᶠ x in 𝓝 p, C * ‖d x‖ < 1 :=
    (continuousAt_const.mul hd.norm).eventually_lt_const (by simp [hp])
  refine ⟨N,C,Nat.succ_pos _,Finset.sum_nonneg (fun i _ => hK i),?_⟩
  filter_upwards [hsmall, Filter.eventually_all.mpr he] with x hx he' i r hr hi
  have h1 : r^(m i) ≤ C * ‖d x‖ := (he' i r hr hi).trans
    (mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := K) (fun j _ => hK j)
      (Finset.mem_univ i)) (norm_nonneg _))
  have h2 : r ≤ 1 := (pow_le_one_iff_of_nonneg hr (hm i).ne').mp (h1.trans hx.le)
  exact (pow_le_pow_of_le_one hr h2
    ((Finset.single_le_sum_of_canonicallyOrdered (f := m)
      (Finset.mem_univ i)).trans (Nat.le_succ _))).trans h1

variable {n : ℕ} {c : Fin (n+1) → V → ℂ} {f : V × ℂ → ℂ}

def traceAt (c : Fin (n+1) → V → ℂ) (f : V × ℂ → ℂ) (x : V) :=
  ∑ y ∈ (family c x).roots.toFinset, f (x,y)

def Growth (c : Fin (n+1) → V → ℂ) (p : V) (f : V × ℂ → ℂ) (N k : ℕ) :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ x in 𝓝 p,
    OnFibre c x (fun z => ‖f z‖^N ≤ K * ‖branch c x‖^k)

omit [NormedAddCommGroup V] [NormedSpace ℂ V] in
theorem enumerate (ht : ∀ x, c (Fin.last n) x = 1) {x} (hx : branch c x ≠ 0)
    (f : V × ℂ → ℂ) : ∃ u : Fin n → ℂ,
      (∀ j, moment u j = traceAt c (f^(j.val+1)) x) ∧
      ∀ y, polynomialFamily c (x,y) = 0 → ‖f (x,y)‖ ≤ ‖u‖ := by
  let S := (family c x).roots.toFinset
  have hcard : Fintype.card S = n := by
    rw [Fintype.card_coe,Multiset.toFinset_card_of_nodup
      (nodup_roots ((branch_ne ht x).mp hx)),← (IsAlgClosed.splits _).natDegree_eq_card_roots,
      (family_monic ht x).2]
  let e := (Fintype.equivFinOfCardEq hcard).symm
  let u := fun i => f (x,(e i).val)
  refine ⟨u,?_,?_⟩
  · intro j
    have h := e.sum_comp (fun t : S => f (x,t.val)^(j.val+1))
    unfold traceAt
    rw [Finset.sum_subtype S (p := fun t => t ∈ S) (fun _ => Iff.rfl)]
    simpa only [Pi.pow_apply,moment,u] using h
  · intro y hy
    have h : y ∈ S := Multiset.mem_toFinset.mpr ((mem_roots (family_monic ht x).1.ne_zero).mpr hy)
    have he : u (e.symm ⟨y,h⟩) = f (x,y) := by simp [u]
    rw [← he]
    exact norm_le_pi_norm _ _

theorem growth_of_moments [FiniteDimensional ℂ V] (hn : 0 < n)
    (ht : ∀ x, c (Fin.last n) x = 1) (hc : ∀ i, AnalyticAt ℂ (c i) p) (hp : branch c p = 0)
    (s : Fin n → V → ℂ) (ha : ∀ j, AnalyticAt ℂ (s j) p)
    (hz : ∀ j, ∀ᶠ x in 𝓝 p, branch c x = 0 → s j x = 0)
    (he : ∀ j, ∀ᶠ x in 𝓝 p, branch c x ≠ 0 → s j x = traceAt c (f^(j.val+1)) x) :
    ∃ N, 0 < N ∧ Growth c p f N 1 := by
  have hd := branch_analytic hc
  obtain ⟨m,K,hm,hK,hpow⟩ := uniform_powers hd.continuousAt hp
    (fun j x r => r = ‖s j x‖) (by
      intro j
      obtain ⟨m,K,hm,hK,h⟩ := zero_estimate hd (ha j) (hz j)
      exact ⟨m,K,hm,hK,h.mono (fun _ hx _ _ e => e.symm ▸ hx)⟩)
  obtain ⟨ε,hε,hbound⟩ := moment_bound n
  have hs (j) : ∀ᶠ x in 𝓝 p, ‖s j x‖ < ε :=
    (ha j).continuousAt.norm.eventually_lt_const (by simpa [(hz j).self_of_nhds hp])
  refine ⟨n*m,Nat.mul_pos hn hm,K/ε^m,by positivity,?_⟩
  filter_upwards [Filter.eventually_all.mpr he,Filter.eventually_all.mpr hs,hpow]
    with x hx hsx hpx hb y hy
  obtain ⟨u,hu,hu'⟩ := enumerate ht hb f
  have he' (j) : moment u j = s j x := (hu j).trans (hx j hb).symm
  apply (pow_le_pow_left₀ (norm_nonneg _) (hu' y hy) (n*m)).trans
  rcases hbound u (fun j => by rw [he']; exact hsx j) with e | ⟨j,hj⟩
  · rw [e,norm_zero,zero_pow (Nat.mul_pos hn hm).ne']
    positivity
  · rw [he'] at hj
    rw [pow_mul,pow_one,div_mul_eq_mul_div]
    apply (pow_le_pow_left₀ (by positivity) hj m).trans
    rw [div_pow]
    exact div_le_div_of_nonneg_right (hpx j _ (norm_nonneg _) rfl) (by positivity)

end Oka.Weak
