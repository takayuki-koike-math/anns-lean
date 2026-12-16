module

public import Oka.TraceKernel
public import Oka.EndEquations

/-! A normalization argument with the trace kernel. Finite generation at one fibre spreads to a whole neighbourhood. -/

@[expose] public section
noncomputable section
open Set Filter Polynomial
open scoped Topology ContDiff Classical
namespace Oka.Weak
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open Second FiniteMap
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

variable {n : ℕ} {p : V} {c : Fin (n+1) → V → ℂ}
variable {I : Type} [Fintype I] {G : I → V × ℂ → ℂ} {f g : V × ℂ → ℂ}
variable {J : Type} [Fintype J] {H : J → V × ℂ → ℂ}

def Preserves (c : Fin (n+1) → V → ℂ) (G : I → V × ℂ → ℂ)
    (H : J → V × ℂ → ℂ) (p : V) :=
  ∀ f, Mem c H p (pull (branch c) * f) → (∀ j, Mem c H p (f * H j)) → Mem c G p f

theorem end_closed (hn : 0 < n) (ht : ∀ x, c (Fin.last n) x = 1)
    (hc : ∀ i, AnalyticAt ℂ (c i) p) (hH : ∀ j, WeakAt c (H j) p)
    (hG : ∀ f, WeakAt c f p → Mem c G p f) :
    ∀ᶠ q in 𝓝 p, Preserves c G H q := by
  obtain ⟨m,R,hR,hz,hgen⟩ := stable_generated hn ht hc hH
  let F := fun l => multiplier c H (R l)
  have hF (l) : Mem c G p (F l) := by
    apply hG
    apply multiplier_weak hc hH (hR l)
    filter_upwards [hz] with x hx
    have e : combine R x (fun j => if l = j then 1 else 0) = fun i => R l i x := by
      funext i; simp [combine]
    rw [← e]
    exact hx _
  filter_upwards [hgen,Filter.eventually_all.mpr (fun l => (hF l).near)] with q hq hFq f hdf hfh
  apply mem_combine hFq
  obtain ⟨a,ha,hae⟩ := hdf
  choose b hb hbe using hfh
  let u := Sum.elim a (fun ji : J × J => b ji.1 ji.2)
  have hu (i) : AnalyticAt ℂ (u i) q := by
    cases i with
    | inl i => exact ha i
    | inr ji => exact hb _ _
  have he : ∀ᶠ x in 𝓝 q, stable c H x (fun i => u i x) := by
    filter_upwards [hae,Filter.eventually_all.mpr hbe] with x hx hxx j hd y hy
    change ((∑ i, a i x * H i (x,y)) / branch c x) * H j (x,y) = _
    rw [← hx hd y hy,Pi.mul_apply,show pull (branch c) (x,y) = branch c x from rfl,
      mul_div_cancel_left₀ _ hd]
    exact hxx j hd y hy
  obtain ⟨r,hr,hre⟩ := hq u hu he
  refine ⟨r,hr,?_⟩
  filter_upwards [hae,hre] with x hx hxx hd y hy
  have hh (i : J) : a i x = ∑ l, r l x * R l (.inl i) x := hxx (.inl i)
  apply mul_left_cancel₀ hd
  have h' : branch c x * f (x,y) = ∑ i, a i x * H i (x,y) := hx hd y hy
  rw [h', Finset.mul_sum]
  have eq (l) : branch c x * (r l x * F l (x,y)) =
      r l x * ∑ i, R l (.inl i) x * H i (x,y) := by
    unfold F multiplier
    rw [Pi.div_apply,mul_left_comm,show pull (branch c) (x,y) = branch c x from rfl,
      mul_div_cancel₀ _ hd]
    rfl
  simp only [eq,hh,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

omit [FiniteDimensional ℂ V] in
theorem factor_growth (hf : WeakAt c f p) :
    Growth c p (pull (branch c) * f) 1 1 := by
  obtain ⟨K,hK,he⟩ := hf.bound
  refine ⟨K,hK,?_⟩
  filter_upwards [he] with x hx hd y hy
  rw [Pi.mul_apply,norm_mul,pow_one,pow_one,mul_comm]
  exact mul_le_mul_of_nonneg_right (hx hd y hy) (norm_nonneg _)

omit [FiniteDimensional ℂ V] in
theorem descend (hc : ∀ i, AnalyticAt ℂ (c i) p)
    (hd : ∀ f, WeakAt c f p → Mem c G p (pull (branch c) * f))
    {N : ℕ} (hN : 0 < N) (hH : ∀ j, WeakAt c (H j) p) (ho : ∀ j, Growth c p (H j) N 1)
    (hj : ∀ f, Mem c G p f → (∃ k, 0 < k ∧ Growth c p f k 1) → Mem c H p f)
    (he : Preserves c G H p) : ∀ f, WeakAt c f p → Mem c G p f := by
  have main (k : ℕ) (hk : k ≤ N) : ∀ f, WeakAt c f p → Growth c p f N k → Mem c G p f := by
    induction hk using Nat.decreasingInduction with
    | self =>
      intro f hf hg
      obtain ⟨a,ha,h⟩ := hd _ (hg.divide hc hf hN)
      refine ⟨a,ha,?_⟩
      filter_upwards [h] with x hx hb y hy
      rw [← hx hb y hy,Pi.mul_apply,Pi.div_apply,
        show pull (branch c) (x,y) = branch c x from rfl,mul_div_cancel₀ _ hb]
    | of_succ k _ ih =>
      intro f hf hg
      apply he f (hj _ (hd f hf) ⟨1,one_pos,factor_growth hf⟩)
      intro j
      exact hj _ (ih _ (hf.mul (hH j)) (hg.mul (ho j)))
        ⟨N,hN,(hf.growth N).mul (ho j)⟩
  exact fun f hf => main 0 (Nat.zero_le _) f hf (hf.growth N)

omit [FiniteDimensional ℂ V] in
theorem invertible_case (hc : ∀ i, AnalyticAt ℂ (c i) p)
    (hp : branch c p ≠ 0) (hd : ∀ f, WeakAt c f p → Mem c G p (pull (branch c) * f)) :
    ∀ f, WeakAt c f p → Mem c G p f := by
  intro f hf
  obtain ⟨a,ha,he⟩ := hd f hf
  refine ⟨fun i x => a i x / branch c x, fun i => (ha i).div (branch_analytic hc) hp, ?_⟩
  filter_upwards [he] with x hx hb y hy
  have e : branch c x * f (x,y) = ∑ i, a i x * G i (x,y) := hx hb y hy
  simp only [div_mul_eq_mul_div,← Finset.sum_div,← e,mul_div_cancel_left₀ _ hb]

/-- The generators here work at every nearby fibre for functions defined only there.
The values on the branch divisor are ignored throughout. -/
theorem uniform_generation (hn : 0 < n) (ht : ∀ x, c (Fin.last n) x = 1)
    (hc : ∀ i, AnalyticAt ℂ (c i) p) :
    ∃ (m : ℕ) (G : Fin m → V × ℂ → ℂ), (∀ i, WeakAt c (G i) p) ∧
      ∀ᶠ q in 𝓝 p, ∀ f, WeakAt c f q → Mem c G q f := by
  obtain ⟨m,G,hg,hG⟩ := finite_stalk hn ht hc
  refine ⟨m,G,hg,?_⟩
  have hca := Filter.eventually_all.mpr (fun i => (hc i).eventually_analyticAt)
  have hdm := denominator_mem hn ht hc hG
  by_cases hp : branch c p = 0
  · by_cases hd : ∃ᶠ x in 𝓝 p, branch c x ≠ 0
    · obtain ⟨l,N,H,hN,hH,ho,hj⟩ := trace_kernel hn ht hc hp hd hg hG
      filter_upwards [hca,hdm,hj,end_closed hn ht hc hH hG,
        Filter.eventually_all.mpr (fun j => (ho j).near),
        Filter.eventually_all.mpr (fun j => (hH j).near)] with q hq hdq hjq heq hoq hHq
      exact descend hq hdq hN hHq hoq hjq heq
    · have hz : ∀ᶠ x in 𝓝 p, branch c x = 0 := by simpa using not_frequently.mp hd
      filter_upwards [hz.eventually_nhds] with q hq f _
      exact ⟨fun _ _ => 0,fun _ => analyticAt_const,hq.mono fun _ hx hb => (hb hx).elim⟩
  · filter_upwards [hca,hdm,(branch_analytic hc).continuousAt.eventually_ne hp]
      with q hq hdq hne using invertible_case hq hne hdq

end Oka.Weak
