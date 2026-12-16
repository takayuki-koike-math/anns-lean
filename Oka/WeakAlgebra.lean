module

public import Oka.TraceBound

/-! Local operations on bounded functions, holomorphic combinations and quantitative orders. -/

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
variable {N k : ℕ}

def pull (a : V → ℂ) (z : V × ℂ) := a z.1

def lin (a : I → V → ℂ) (G : I → V × ℂ → ℂ) (z : V × ℂ) := ∑ i, a i z.1 * G i z

theorem WeakAt.near (h : WeakAt c f p) : ∀ᶠ q in 𝓝 p, WeakAt c f q := by
  obtain ⟨M,hM,h⟩ := h
  exact h.eventually_nhds.mono (fun _ hq => ⟨M,hM,hq⟩)

theorem WeakAt.regular (h : WeakAt c f p) :
    ∀ᶠ x in 𝓝 p, OnFibre c x (Regular (hypersurface c) f) := by
  obtain ⟨_,_,he⟩ := h
  filter_upwards [he] with x hx hb y hy using (hx hb y hy).1

theorem WeakAt.bound (h : WeakAt c f p) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ x in 𝓝 p, OnFibre c x (fun z => ‖f z‖ ≤ M) := by
  obtain ⟨M,hm,he⟩ := h
  refine ⟨M,hm,?_⟩
  filter_upwards [he] with x hx hb y hy using (hx hb y hy).2

theorem WeakAt.mul (hf : WeakAt c f p) (hg : WeakAt c g p) : WeakAt c (f*g) p := by
  obtain ⟨M,hm,hf⟩ := hf
  obtain ⟨K,hk,hg⟩ := hg
  refine ⟨M*K,mul_nonneg hm hk,?_⟩
  filter_upwards [hf,hg] with x hx hxx hb y hy
  obtain ⟨⟨u,hu,hu'⟩,hf'⟩ := hx hb y hy
  obtain ⟨⟨v,hv,hv'⟩,hg'⟩ := hxx hb y hy
  refine ⟨⟨u*v,hu.mul hv,?_⟩,?_⟩
  · filter_upwards [hu',hv'] with w hw hw' hz using congrArg₂ (·*·) (hw hz) (hw' hz)
  · rw [Pi.mul_apply,norm_mul]
    exact mul_le_mul hf' hg' (norm_nonneg _) hm

theorem WeakAt.add (hf : WeakAt c f p) (hg : WeakAt c g p) : WeakAt c (f+g) p := by
  obtain ⟨M,hm,hf⟩ := hf
  obtain ⟨K,hk,hg⟩ := hg
  refine ⟨M+K,add_nonneg hm hk,?_⟩
  filter_upwards [hf,hg] with x hx hxx hb y hy
  obtain ⟨⟨u,hu,hu'⟩,hf'⟩ := hx hb y hy
  obtain ⟨⟨v,hv,hv'⟩,hg'⟩ := hxx hb y hy
  refine ⟨⟨u+v,hu.add hv,?_⟩,(norm_add_le ..).trans (add_le_add hf' hg')⟩
  filter_upwards [hu',hv'] with w hw hw' hz using congrArg₂ (·+·) (hw hz) (hw' hz)

theorem weak_const (c : Fin (n+1) → V → ℂ) (p : V) (a : ℂ) :
    WeakAt c (fun _ => a) p :=
  ⟨‖a‖,norm_nonneg _,Eventually.of_forall fun _ _ _ _ =>
    ⟨⟨fun _ => a,analyticAt_const,Eventually.of_forall fun _ _ => rfl⟩,le_rfl⟩⟩

theorem WeakAt.pow (hf : WeakAt c f p) (k : ℕ) : WeakAt c (f^k) p := by
  induction k with
  | zero => rw [pow_zero]; exact weak_const c p 1
  | succ k ih => rw [pow_succ]; exact ih.mul hf

theorem weak_pull (c : Fin (n+1) → V → ℂ) {a : V → ℂ} (ha : AnalyticAt ℂ a p) :
    WeakAt c (pull a) p := by
  refine ⟨‖a p‖+1,by positivity,?_⟩
  filter_upwards [ha.eventually_analyticAt, ha.continuousAt.norm.eventually_lt_const (lt_add_one _)]
    with x hx hx' _ y _
  exact ⟨⟨pull a,hx.comp_of_eq analyticAt_fst rfl,Eventually.of_forall fun _ _ => rfl⟩,hx'.le⟩

theorem weak_lin (hG : ∀ i, WeakAt c (G i) p) {a : I → V → ℂ} (ha : ∀ i, AnalyticAt ℂ (a i) p) :
    WeakAt c (lin a G) p := by
  have h (s : Finset I) : WeakAt c (∑ i ∈ s, pull (a i) * G i) p := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact weak_const _ _ 0
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact ((weak_pull c (ha i)).mul (hG i)).add ih
  rw [show lin a G = ∑ i, pull (a i) * G i by funext z; rw [Finset.sum_apply]; rfl]
  exact h Finset.univ

theorem weak_of_fibre (ht : ∀ x, c (Fin.last n) x = 1)
    (hc : ∀ i, AnalyticAt ℂ (c i) p)
    (hf : ∀ y, polynomialFamily c (p,y) = 0 → AnalyticAt ℂ f (p,y)) : WeakAt c f p := by
  let S := {y | polynomialFamily c (p,y) = 0}
  let : Fintype S := (finite_roots ht p).fintype
  let K := ∑ y : S, (‖f (p,y)‖ + 1)
  have he := all_roots_near hc ht (B := fun z => AnalyticAt ℂ f z ∧ ‖f z‖ ≤ K) (by
    intro y hy
    have hl : ‖f (p,y)‖ + 1 ≤ K := Finset.single_le_sum (f := fun t : S => ‖f (p,t)‖ + 1)
      (fun _ _ => by positivity) (Finset.mem_univ ⟨y,hy⟩)
    exact (hf _ hy).eventually_analyticAt.and (((hf _ hy).continuousAt.norm.eventually_lt_const
      (lt_add_one _)).mono (fun _ hw => hw.le.trans hl)))
  refine ⟨K, Finset.sum_nonneg fun _ _ => by positivity, ?_⟩
  filter_upwards [he] with x hx _ y hy
  exact ⟨⟨f,(hx y hy).1,Eventually.of_forall fun _ _ => rfl⟩,(hx y hy).2⟩

theorem Mem.near (h : Mem c G p f) : ∀ᶠ q in 𝓝 p, Mem c G q f := by
  obtain ⟨a,ha,he⟩ := h
  filter_upwards [Filter.eventually_all.mpr (fun i => (ha i).eventually_analyticAt),
    he.eventually_nhds] with q hq hh using ⟨a,hq,hh⟩

theorem mem_combine {J : Type} [Fintype J] {F : J → V × ℂ → ℂ}
    (h : ∀ j, Mem c G p (F j)) (hf : Mem c F p f) : Mem c G p f := by
  choose b hb hbe using h
  obtain ⟨a,ha,he⟩ := hf
  refine ⟨fun i x => ∑ j, a j x * b j i x,
    fun i => analytic_sum _ (fun j x => a j x * b j i x)
      (fun j _ => (ha j).mul (hb j i)),?_⟩
  filter_upwards [he,Filter.eventually_all.mpr hbe] with x hx hxx hbx y hy
  have e (j) := hxx j hbx y hy
  rw [hx hbx y hy]
  simp only [e, Finset.sum_mul, Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

omit [NormedSpace ℂ V] in
theorem Growth.near (h : Growth c p f N k) : ∀ᶠ q in 𝓝 p, Growth c q f N k := by
  obtain ⟨K,hK,he⟩ := h
  exact he.eventually_nhds.mono (fun _ hq => ⟨K,hK,hq⟩)

theorem WeakAt.growth (hf : WeakAt c f p) (N : ℕ) : Growth c p f N 0 := by
  obtain ⟨K,hK,he⟩ := hf.bound
  refine ⟨K^N,by positivity,?_⟩
  filter_upwards [he] with x hx hb y hy
  rw [pow_zero,mul_one]
  exact pow_le_pow_left₀ (norm_nonneg _) (hx hb y hy) _

omit [NormedSpace ℂ V] in
theorem Growth.mul (h : Growth c p f N k) (hg : Growth c p g N 1) :
    Growth c p (f*g) N (k+1) := by
  obtain ⟨K,hK,he⟩ := h
  obtain ⟨L,hL,hl⟩ := hg
  refine ⟨K*L,by positivity,?_⟩
  filter_upwards [he,hl] with x hx hxx hb y hy
  rw [Pi.mul_apply,norm_mul,mul_pow,pow_succ,mul_mul_mul_comm]
  exact mul_le_mul (hx hb y hy) (by simpa only [pow_one] using hxx hb y hy) (by positivity)
    (by positivity)

theorem divide_of_bound (hc : ∀ i, AnalyticAt ℂ (c i) p)
    (hf : WeakAt c f p) (K : ℝ) (hK : 0 ≤ K)
    (he : ∀ᶠ x in 𝓝 p, OnFibre c x (fun z => ‖f z / branch c x‖ ≤ K)) :
    WeakAt c (f / pull (branch c)) p := by
  refine ⟨K,hK,?_⟩
  filter_upwards [he,hf.regular,(branch_analytic hc).eventually_analyticAt] with x hx hx' ha hb y hy
  obtain ⟨g,hg,hge⟩ := hx' hb y hy
  have hd : AnalyticAt ℂ (pull (branch c)) (x,y) := ha.comp_of_eq analyticAt_fst rfl
  refine ⟨⟨g / pull (branch c),hg.div hd hb,?_⟩,hx hb y hy⟩
  filter_upwards [hge] with z hz h using congrArg (· / branch c z.1) (hz h)

theorem Growth.divide (hc : ∀ i, AnalyticAt ℂ (c i) p)
    (hf : WeakAt c f p) (h : Growth c p f N N) (hn : 0 < N) :
    WeakAt c (f / pull (branch c)) p := by
  obtain ⟨K,hK,he⟩ := h
  apply divide_of_bound hc hf (max 1 K) (zero_le_one.trans (le_max_left _ _))
  filter_upwards [he] with x hx hb y hy
  apply le_of_pow_le_pow_left₀ hn.ne' (zero_le_one.trans (le_max_left _ _))
  rw [norm_div,div_pow,div_le_iff₀ (pow_pos (norm_pos_iff.mpr hb) _)]
  refine (hx hb y hy).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact (le_max_right 1 K).trans
    ((pow_one (max 1 K)).symm.le.trans (pow_le_pow_right₀ (le_max_left _ _) hn))

theorem growth_uniform (hc : ∀ i, AnalyticAt ℂ (c i) p) (hp : branch c p = 0)
    (hG : ∀ i, ∃ N, 0 < N ∧ Growth c p (G i) N 1) :
    ∃ N, 0 < N ∧ ∀ i, Growth c p (G i) N 1 := by
  let A := fun i x r => branch c x ≠ 0 ∧
    ∃ y, polynomialFamily c (x,y) = 0 ∧ r = ‖G i (x,y)‖
  obtain ⟨N,K,hN,hK,he⟩ := uniform_powers (branch_analytic hc).continuousAt hp A (by
    intro i
    obtain ⟨N,hN,K,hK,he⟩ := hG i
    refine ⟨N,K,hN,hK,?_⟩
    filter_upwards [he] with x hx r _
    rintro ⟨hb,y,hy,rfl⟩
    simpa only [pow_one] using hx hb y hy)
  refine ⟨N,hN,fun i => ⟨K,hK,?_⟩⟩
  filter_upwards [he] with x hx hb y hy
  rw [pow_one]
  exact hx i _ (norm_nonneg _) ⟨hb,y,hy,rfl⟩

end Oka.Weak
