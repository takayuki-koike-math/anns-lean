module

public import Oka.Vanishing

/-! One more homogeneous linear constraint on an analytic subset is a relation
between the previous generators and generators of the full vanishing ideal. -/

@[expose] public section
noncomputable section
open Set Filter Polynomial
open scoped Topology ContDiff Classical
namespace Oka.Second
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]


variable {ι : Type} [Fintype ι] {p : V}

omit [NormedAddCommGroup V] [NormedSpace ℂ V] in
theorem contract {m : ℕ} (a : ι → V → ℂ) (G : Fin m → ι → V → ℂ)
    (x : V) (v : Fin m → ℂ) :
    (∑ i, a i x * combine G x v i) = ∑ j, (∑ i, a i x * G j i x) * v j := by
  simp only [combine, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => by ring))

omit [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℂ V] in
theorem combine_comp {m n : ℕ} (G : Fin m → ι → V → ℂ) (D : Fin n → Fin m → V → ℂ)
    (x : V) (v : Fin n → ℂ) :
    combine (fun l i z => combine G z (fun j => D l j z) i) x v =
      combine G x (fun j => ∑ l, v l * D l j x) := by
  funext i
  simp only [combine, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

theorem Restricts.equation [FiniteDimensional ℂ V] {Z : Set V} (hZ : Vanish Z p)
    (a : ι → V → ℂ) (ha : ∀ i, AnalyticAt ℂ (a i) p) :
    Restricts p (fun x v => x ∈ Z → (∑ i, a i x * v i) = 0) := by
  rintro B ⟨m, G, hG, hGB, hGen⟩
  obtain ⟨n, g, hg, hgz, hgen⟩ := hZ
  let A : Fin m ⊕ Fin n → V → ℂ :=
    Sum.elim (fun j x => ∑ i, a i x * G j i x) (fun k x => -g k x)
  have hA (i) : AnalyticAt ℂ (A i) p := by
    cases i with
    | inl j =>
      exact analytic_sum Finset.univ (fun i x => a i x * G j i x)
        (fun i _ => (ha i).mul (hG j i))
    | inr k => exact (hg k).neg
  have he (x : V) (v : Fin m ⊕ Fin n → ℂ) :
      (∑ i, A i x * v i) = (∑ i, a i x * combine G x (fun j => v (.inl j)) i)
        - ∑ k, v (.inr k) * g k x := by
    rw [Fintype.sum_sum_type, contract, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    simp [A, mul_comm]
  obtain ⟨D⟩ := exists_relationGenerators A p hA
  let L (l : Fin D.count) (j : Fin m) := D.generator l (.inl j)
  let H (l : Fin D.count) (i : ι) (x : V) := combine G x (fun j => L l j x) i
  have hD : ∀ᶠ x in 𝓝 p, x ∈ D.domain := D.isOpen.mem_nhds D.point_mem
  refine ⟨_, H, ?_, ?_, ?_⟩
  · intro l i
    exact analytic_sum _ (fun j x => L l j x * G j i x)
      (fun j _ => (D.generator_analytic l (.inl j) p D.point_mem).mul (hG j i))
  · filter_upwards [hD, hGB, hgz] with x hx hb hz v
    refine ⟨?_, ?_⟩
    · unfold H
      rw [combine_comp]
      exact hb _
    · intro hxz
      have rel (l) : (∑ i, a i x * H l i x) = 0 := by
        have hr := D.relation l x hx
        rw [he x (fun i => D.generator l i x)] at hr
        simpa only [hz hxz, mul_zero, Finset.sum_const_zero, sub_zero] using hr
      rw [contract]
      simp [rel]
  · have haa := Filter.eventually_all.mpr (fun i => (ha i).eventually_analyticAt)
    filter_upwards [hD, hGen, hgen, haa] with q hq hqG hqg hqa f hf hfv
    obtain ⟨u, hu, heu⟩ := hqG f hf (hfv.mono (fun _ hv => hv.1))
    let t := fun x => ∑ i, a i x * f i x
    have ht : AnalyticAt ℂ t q := analytic_sum _ (fun i x => a i x * f i x)
      (fun i _ => (hqa i).mul (hf i))
    obtain ⟨w, hw, hew⟩ := hqg t ht (hfv.mono (fun _ hv => hv.2))
    let b : Fin m ⊕ Fin n → V → ℂ := Sum.elim u w
    have hb (i) : AnalyticAt ℂ (b i) q := by
      cases i with
      | inl j => exact hu j
      | inr k => exact hw k
    have hr : ∀ᶠ x in 𝓝 q, (∑ i, A i x * b i x) = 0 := by
      filter_upwards [heu, hew] with x hux hwx
      rw [he x (fun i => b i x), sub_eq_zero]
      change (∑ i, a i x * combine G x (fun j => u j x) i) = ∑ k, w k x * g k x
      simp only [← hux]
      exact hwx
    obtain ⟨c, hc, hec⟩ := D.local_combination q hq b hb hr
    refine ⟨c, hc, ?_⟩
    filter_upwards [heu, hec] with x hx hec' i
    rw [hx i]
    unfold H
    rw [combine_comp]
    have hux (j) : u j x = ∑ l, c l x * L l j x := hec' (.inl j)
    simp only [hux]

end Oka.Second
