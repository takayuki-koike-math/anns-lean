module

public import Oka.TracePairing

/-! The trace pairing defines a uniformly generated module of elements vanishing over the branch divisor. -/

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

def Pairing (c : Fin (n+1) → V → ℂ) (p : V) (G : I → V × ℂ → ℂ)
    (A : I → I → V → ℂ) := ∀ i j, TraceRep c p (G i * G j) (A i j)

def Null (c : Fin (n+1) → V → ℂ) (A : I → I → V → ℂ) (x : V) (v : I → ℂ) :=
  ∀ i, branch c x = 0 → ∑ j, A i j x * v j = 0

variable {A : I → I → V → ℂ}

omit [FiniteDimensional ℂ V] in
theorem Pairing.near (h : Pairing c p G A) : ∀ᶠ q in 𝓝 p, Pairing c q G A :=
  Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (fun j => (h i j).near))

theorem Pairing.generated (hc : ∀ i, AnalyticAt ℂ (c i) p) (h : Pairing c p G A) :
    Generated p (Null c A) := by
  have hv := okaII _ _ _ ((AnalyticSetAt.full p).cut (branch_analytic hc))
  exact ((Restricts.all _ (fun i => Restricts.equation hv (A i) (fun j => (h i j).1))).generated).congr
    (fun x v => by simp [Null])

omit [FiniteDimensional ℂ V] in
theorem Pairing.trace_lin (ht : ∀ x, c (Fin.last n) x = 1) (h : Pairing c p G A)
    {a : I → V → ℂ} (ha : ∀ i, AnalyticAt ℂ (a i) p)
    (he : ∀ᶠ x in 𝓝 p, OnFibre c x (fun z => f z = ∑ i, a i x * G i z)) (i : I) :
    TraceRep c p (f * G i) (fun x => ∑ j, A i j x * a j x) := by
  refine ⟨analytic_sum _ (fun j x => A i j x * a j x) (fun j _ => (h i j).1.mul (ha j)),?_⟩
  filter_upwards [he,Filter.eventually_all.mpr (fun j => (h i j).2)] with x hx hxx hb
  rw [trace_linear (G := G) ht (fun j => a j x) (hx hb)]
  exact Finset.sum_congr rfl fun j _ => by rw [hxx j hb,mul_comm (G i),mul_comm]

theorem Pairing.growth (hn : 0 < n)
    (ht : ∀ x, c (Fin.last n) x = 1) (hc : ∀ i, AnalyticAt ℂ (c i) p)
    (hp : branch c p = 0) (h : Pairing c p G A)
    (hG : ∀ f, WeakAt c f p → Mem c G p f) (hf : WeakAt c f p)
    {a : I → V → ℂ} (ha : ∀ i, AnalyticAt ℂ (a i) p)
    (he : ∀ᶠ x in 𝓝 p, OnFibre c x (fun z => f z = ∑ i, a i x * G i z))
    (hz : ∀ᶠ x in 𝓝 p, Null c A x (fun j => a j x)) :
    ∃ N, 0 < N ∧ Growth c p f N 1 := by
  let t := fun i x => ∑ j, A i j x * a j x
  have htr (i) : TraceRep c p (f * G i) (t i) := h.trace_lin ht ha he i
  choose b hb hbe using fun j : Fin n => hG _ (hf.pow j.val)
  let s := fun j x => ∑ i, b j i x * t i x
  apply growth_of_moments hn ht hc hp s
  · exact fun j => analytic_sum _ (fun i x => b j i x * t i x)
      (fun i _ => (hb j i).mul (htr i).1)
  · intro j
    filter_upwards [hz] with x hx hbx
    exact Finset.sum_eq_zero (fun i _ => mul_eq_zero_of_right _ (hx i hbx))
  · intro j
    filter_upwards [hbe j, Filter.eventually_all.mpr (fun i => (htr i).2)] with x hx hxx hb'
    rw [pow_succ, trace_linear (G := G) ht (fun i => b j i x) (hx hb')]
    exact Finset.sum_congr rfl fun i _ => by rw [hxx i hb',mul_comm f]

omit [FiniteDimensional ℂ V] in
theorem Pairing.null_of_growth (ht : ∀ x, c (Fin.last n) x = 1)
    (hc : ∀ i, AnalyticAt ℂ (c i) p) (hd : ∃ᶠ x in 𝓝 p, branch c x ≠ 0)
    (h : Pairing c p G A) (hg : ∀ i, WeakAt c (G i) p)
    {a : I → V → ℂ} (ha : ∀ i, AnalyticAt ℂ (a i) p)
    (he : ∀ᶠ x in 𝓝 p, OnFibre c x (fun z => f z = ∑ i, a i x * G i z))
    {N : ℕ} (hn : 0 < N) (hf : Growth c p f N 1) :
    ∀ᶠ x in 𝓝 p, Null c A x (fun j => a j x) := by
  filter_upwards [Filter.eventually_all.mpr (fun i => (h.trace_lin ht ha he i).near),
    Filter.eventually_all.mpr (fun i => (hc i).eventually_analyticAt),
    Filter.eventually_all.mpr (fun i => (hg i).near),hf.near,dense_near (branch_analytic hc) hd]
    with q hq hqc hqg hqf hqd i h0
  exact (hq i).vanish ht hqc hqd h0 hn hqf (hqg i)

/-- H controls the weak functions in the span of G whose suitable powers are O(|branch|).
A single exponent works for every Hᵢ. -/
theorem trace_kernel (hn : 0 < n)
    (ht : ∀ x, c (Fin.last n) x = 1) (hc : ∀ i, AnalyticAt ℂ (c i) p)
    (hp : branch c p = 0) (hd : ∃ᶠ x in 𝓝 p, branch c x ≠ 0)
    (hg : ∀ i, WeakAt c (G i) p) (hG : ∀ f, WeakAt c f p → Mem c G p f) :
    ∃ (m N : ℕ) (H : Fin m → V × ℂ → ℂ), 0 < N ∧ (∀ j, WeakAt c (H j) p) ∧
      (∀ j, Growth c p (H j) N 1) ∧ ∀ᶠ q in 𝓝 p, ∀ f, Mem c G q f →
        (∃ k, 0 < k ∧ Growth c q f k 1) → Mem c H q f := by
  choose A ha using fun i j => trace_extension hn ht hc ((hg i).mul (hg j))
  have h : Pairing c p G A := ha
  obtain ⟨m,R,hR,hz,hgen⟩ := h.generated hc
  let H := fun j => lin (R j) G
  have hH (j) : WeakAt c (H j) p := weak_lin hg (hR j)
  have horder (j) : ∃ N, 0 < N ∧ Growth c p (H j) N 1 := by
    apply h.growth hn ht hc hp hG (hH j) (hR j) (Eventually.of_forall fun _ _ _ _ => rfl)
    filter_upwards [hz] with x hx
    have he : combine R x (fun k => if j = k then 1 else 0) = fun i => R j i x := by
      funext i
      simp [combine]
    rw [← he]
    exact hx _
  obtain ⟨N,hN,hord⟩ := growth_uniform hc hp horder
  refine ⟨m,N,H,hN,hH,hord,?_⟩
  filter_upwards [hgen,h.near,Filter.eventually_all.mpr (fun i => (hc i).eventually_analyticAt),
    Filter.eventually_all.mpr (fun i => (hg i).near),dense_near (branch_analytic hc) hd]
    with q hq hqa hqc hqg hqd f hm he
  obtain ⟨a,ha,hae⟩ := hm
  obtain ⟨k,hk,hf⟩ := he
  obtain ⟨b,hb,hbe⟩ := hq a ha (hqa.null_of_growth ht hqc hqd hqg ha hae hk hf)
  refine ⟨b,hb,?_⟩
  filter_upwards [hae,hbe] with x hx hxx hbx y hy
  rw [hx hbx y hy]
  simp only [hxx,combine,H,lin,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]

end Oka.Weak
