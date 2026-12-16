module

public import Oka.FibreLift
public import Oka.Elimination

/-! Generators for the vanishing ideal of a finite projection. One generator is
the monic pivot and the others come from the linear tests on its fibres. -/

@[expose] public section
noncomputable section
open Set Filter Polynomial
open scoped Topology ContDiff Classical
namespace Oka.Second
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]


theorem finite_projection (ind : OkaII V) {n : ℕ}
    (c : Fin (n+1) → V → ℂ) (hc : ∀ i, AnalyticAt ℂ (c i) 0)
    (ht : ∀ x, c (Fin.last n) x = 1)
    {ι : Type} [Fintype ι] (Q : ι → V → ℂ[X]) (hQ : ∀ i, AP (Q i))
    (Z : Set (V × ℂ))
    (hZ : ∀ z, z ∈ Z ↔ polynomialFamily c z = 0 ∧ ∀ i, (Q i z.1).eval z.2 = 0) :
    Vanish Z 0 := by
  have hp : AP (family c) := AP.ofFn c hc
  have hd (x : V) : family c x ≠ 0 ∧ (family c x).natDegree ≤ n := by
    have h1 : (family c x).coeff n = 1 := by
      simp only [family, word, ofFn_coeff_eq_val_of_lt _ (Nat.lt_succ_self n)]
      exact ht x
    exact ⟨fun he => by simp [he] at h1, Nat.le_of_lt_succ (ofFn_natDegree_lt (by omega) _)⟩
  have main : Generated (0 : V) (fun x v => ∀ y, (x,y) ∈ Z → (word n v).eval y = 0) := by
    apply (fibre_tests ind n n (AnalyticSetAt.full 0)
      (show AnalyticAt ℂ (fun _ : V => (1 : ℂ)) 0 from analyticAt_const)
      hp Q hQ (fun x _ _ => hd x)).generated.congr
    intro x v
    simp only [mem_univ, forall_const, ne_eq, one_ne_zero, not_false_eq_true,
      hZ, and_imp, family, word, polynomialFamily]
  obtain ⟨m, G, ha, hg, hgen⟩ := main
  let F : Fin (m+1) → V × ℂ → ℂ := Fin.cons (polynomialFamily c)
    (fun j => polynomialFamily (G j))
  have hzero (z) (hz : z ∈ Z) := ((hZ z).mp hz).1
  have tf : Tendsto Prod.fst (𝓝 (0 : V × ℂ)) (𝓝 (0 : V)) :=
    continuous_fst.continuousAt
  refine ⟨m+1, F, ?_, ?_, ?_⟩
  · rw [Fin.forall_fin_succ]
    simp only [F, Fin.cons_zero, Fin.cons_succ]
    exact ⟨polynomialFamily_analytic c _ hc,
      fun j => polynomialFamily_analytic (G j) _ (ha j)⟩
  · filter_upwards [tf.eventually hg] with z hz hmem
    rw [Fin.forall_fin_succ]
    refine ⟨hzero _ hmem, fun j => ?_⟩
    have he := hz (fun l => if j = l then 1 else 0) z.2 hmem
    have hj : combine G z.1 (fun l => if j = l then 1 else 0) = fun i => G j i z.1 := by
      funext i
      simp [combine]
    rw [hj] at he
    exact he
  · have hca := Filter.eventually_all.mpr (fun i => (hc i).eventually_analyticAt)
    filter_upwards [tf.eventually hgen, tf.eventually hca] with q hq hqa f hf hv
    obtain ⟨r, u, t, hr, hu, ht', hz, he⟩ :=
      lift_vanishing Z c hqa ht hzero f hf hv
    obtain ⟨b, hb, hbe⟩ := hq r hr hz
    let a : Fin (m+1) → V × ℂ → ℂ := Fin.cons t (fun l z => u z * b l z.1)
    refine ⟨a, ?_, ?_⟩
    · rw [Fin.forall_fin_succ]
      simp only [a, Fin.cons_zero, Fin.cons_succ]
      exact ⟨ht', fun j => hu.mul ((hb j).comp_of_eq analyticAt_fst rfl)⟩
    · have tq : Tendsto Prod.fst (𝓝 q) (𝓝 q.1) := continuous_fst.continuousAt
      filter_upwards [he, tq.eventually hbe] with z hez hbz
      have hrz : polynomialFamily r z = ∑ j, b j z.1 * polynomialFamily (G j) z := by
        simp only [polynomialFamily_eq_sum, hbz, combine, Finset.sum_mul,
          Finset.mul_sum, mul_assoc]
        rw [Finset.sum_comm]
      rw [hez, hrz, Fin.sum_univ_succ, add_comm]
      simp only [a, F, Fin.cons_zero, Fin.cons_succ, Finset.mul_sum, mul_assoc]

end Oka.Second
