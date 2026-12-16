module

public import Oka.WeakAlgebra

/-! A trace matrix of bounded functions extends holomorphically. Its kernel on the branch set detects vanishing. -/

@[expose] public section
noncomputable section
open Set Filter Polynomial
open scoped Topology ContDiff Classical
namespace Oka.Weak
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open Second FiniteMap
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

variable {n : ℕ} {p : V} {c : Fin (n+1) → V → ℂ}
variable {I : Type} [Fintype I] {G : I → V × ℂ → ℂ} {f g : V × ℂ → ℂ}

def TraceRep (c : Fin (n+1) → V → ℂ) (p : V) (f : V × ℂ → ℂ) (s : V → ℂ) :=
  AnalyticAt ℂ s p ∧ ∀ᶠ x in 𝓝 p, branch c x ≠ 0 → s x = traceAt c f x

theorem TraceRep.near {s : V → ℂ} (h : TraceRep c p f s) : ∀ᶠ q in 𝓝 p, TraceRep c q f s :=
  h.1.eventually_analyticAt.and h.2.eventually_nhds

theorem trace_extension [FiniteDimensional ℂ V] (hn : 0 < n)
    (ht : ∀ x, c (Fin.last n) x = 1) (hc : ∀ i, AnalyticAt ℂ (c i) p)
    (hf : WeakAt c f p) : ∃ s, TraceRep c p f s := by
  obtain ⟨M,hm,hf⟩ := hf
  obtain ⟨L,hL⟩ := interpolant_bound ht hc M hm (n-1)
  obtain ⟨s,hs,he⟩ := Extension.riemann (f := fun x => (interpolant c f x).coeff (n-1))
    (M := L) (branch_analytic hc) (by
      filter_upwards [hL,hf,Filter.eventually_all.mpr
        (fun j => (hc j).eventually_analyticAt)] with x hx hfx hcx hdx
      exact ⟨interpolant_analytic hn ht hcx hdx (fun y hy => (hfx hdx y hy).1) _,
        hx f (fun y hy => (hfx hdx y hy).2)⟩)
  refine ⟨s,hs,?_⟩
  filter_upwards [he] with x hx hb
  rw [hx hb]
  simp only [interpolant,numerator,traceAt,AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,coeff_C_mul]
  apply Finset.sum_congr rfl
  intro y hy
  obtain ⟨hm,hd⟩ := family_monic ht x
  have h : (family c x).eval y = 0 := (mem_roots hm.ne_zero).mp (Multiset.mem_toFinset.mp hy)
  have hu := (monic_X_sub_C y).of_mul_monic_left (show
    ((X-C y) * (family c x /ₘ (X-C y))).Monic by rw [quotient_root h]; exact hm)
  have hc' := hu.coeff_natDegree
  rw [natDegree_divByMonic _ (monic_X_sub_C _),natDegree_X_sub_C,hd] at hc'
  rw [hc',mul_one]

theorem dense_near {d : V → ℂ} (hd : AnalyticAt ℂ d p) (hn : ∃ᶠ x in 𝓝 p, d x ≠ 0) :
    ∀ᶠ q in 𝓝 p, ∃ᶠ x in 𝓝 q, d x ≠ 0 := by
  obtain ⟨r,hr,ha⟩ := Metric.eventually_nhds_iff_ball.mp hd.eventually_analyticAt
  filter_upwards [Metric.ball_mem_nhds p hr] with q hq
  intro h
  have hz := (show AnalyticOnNhd ℂ d (Metric.ball p r) from ha).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball _ _).isPreconnected hq (show d =ᶠ[𝓝 q] 0 from h.mono fun _ hx => not_not.mp hx)
  apply hn
  filter_upwards [Metric.ball_mem_nhds p hr] with x hx hne using hne (hz hx)

omit [NormedAddCommGroup V] [NormedSpace ℂ V] in
theorem trace_linear (ht : ∀ x, c (Fin.last n) x = 1) {x : V}
    (a : I → ℂ) (he : ∀ y, polynomialFamily c (x,y) = 0 → f (x,y) = ∑ i, a i * G i (x,y)) :
    traceAt c (f*g) x = ∑ i, a i * traceAt c (G i*g) x := by
  simp only [traceAt,Pi.mul_apply,Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ)]
  apply Finset.sum_congr rfl
  intro y hy
  rw [he y ((mem_roots (family_monic ht x).1.ne_zero).mp (Multiset.mem_toFinset.mp hy))]
  simp only [Finset.sum_mul,mul_assoc]

theorem TraceRep.vanish {s : V → ℂ} (h : TraceRep c p (f*g) s)
    (ht : ∀ x, c (Fin.last n) x = 1) (hc : ∀ i, AnalyticAt ℂ (c i) p)
    (hd : ∃ᶠ x in 𝓝 p, branch c x ≠ 0) (hp : branch c p = 0)
    {N : ℕ} (hn : 0 < N) (hf : Growth c p f N 1) (hg : WeakAt c g p) : s p = 0 := by
  obtain ⟨K,hK,he⟩ := hf
  obtain ⟨M,hM,hm⟩ := hg.bound
  by_contra hne
  let a := ‖s p‖ / 2
  have ha : 0 < a := half_pos (norm_pos_iff.mpr hne)
  let ε := a / (n * M + 1)
  have hε : 0 < ε := by unfold ε; positivity
  have hs : ∀ᶠ x in 𝓝 p, a < ‖s x‖ :=
    h.1.continuousAt.norm.eventually_const_lt (half_lt_self (norm_pos_iff.mpr hne))
  have ht' : ∀ᶠ x in 𝓝 p, K * ‖branch c x‖ < ε^N :=
    (continuousAt_const.mul (branch_analytic hc).continuousAt.norm).eventually_lt_const
      (by simpa [hp] using pow_pos hε N)
  apply hd
  filter_upwards [he,hm,hs,ht',h.2] with x hx hm' hs' hε' he' hb
  have hle (y) (hy : y ∈ (family c x).roots.toFinset) : ‖(f*g) (x,y)‖ ≤ ε*M := by
    have hy' := (mem_roots (family_monic ht x).1.ne_zero).mp (Multiset.mem_toFinset.mp hy)
    have hh := hx hb y hy'
    rw [pow_one] at hh
    rw [Pi.mul_apply,norm_mul]
    exact mul_le_mul (le_of_pow_le_pow_left₀ hn.ne' hε.le (hh.trans hε'.le))
      (hm' hb y hy') (norm_nonneg _) hε.le
  apply hs'.not_ge
  rw [he' hb,traceAt]
  apply (norm_sum_le ..).trans
  apply (Finset.sum_le_sum hle).trans
  have hcard := (family c x).roots.toFinset_card_le.trans ((card_roots' _).trans (family_monic ht x).2.le)
  rw [Finset.sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (mul_nonneg hε.le hM)).trans
  have ht'' : ε * (n*M + 1) = a := div_mul_cancel₀ _ (by positivity)
  nlinarith [hε]

end Oka.Weak
