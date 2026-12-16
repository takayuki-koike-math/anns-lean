module

public import Oka.SecondInduction

/-! A monic polynomial in one variable gives a finite closed projection locally on its base. -/

@[expose] public section
noncomputable section
open Set Filter Polynomial
open scoped Topology ContDiff Classical
namespace Oka.FiniteMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open Second Metric HolGerm
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

variable {n : ℕ} {c : Fin (n+1) → V → ℂ} {p : V}

omit [NormedAddCommGroup V] [NormedSpace ℂ V] in
theorem family_monic (ht : ∀ x, c (Fin.last n) x = 1) (x : V) :
    (family c x).Monic ∧ (family c x).natDegree = n := by
  have h1 : (family c x).coeff n = 1 := by
    simp only [family, word, ofFn_coeff_eq_val_of_lt _ (Nat.lt_succ_self n)]
    exact ht x
  have hd : (family c x).natDegree ≤ n := Nat.le_of_lt_succ (ofFn_natDegree_lt (by omega) _)
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one n hd h1,
    natDegree_eq_of_le_of_coeff_ne_zero hd (by rw [h1]; exact one_ne_zero)⟩

omit [NormedAddCommGroup V] [NormedSpace ℂ V] in
theorem finite_roots (ht : ∀ x, c (Fin.last n) x = 1) (x : V) :
    {y | polynomialFamily c (x,y) = 0}.Finite :=
  finite_setOfPred_isRoot (family_monic ht x).1.ne_zero

omit [NormedAddCommGroup V] [NormedSpace ℂ V] in
theorem root_bound (ht : ∀ x, c (Fin.last n) x = 1) (x : V) (y : ℂ)
    (hy : polynomialFamily c (x,y) = 0) :
    ‖y‖ ≤ max 1 (∑ i : Fin n, ‖c i.castSucc x‖) := by
  rw [polynomialFamily_eq_sum, Fin.sum_univ_castSucc, ht, one_mul, Fin.val_last] at hy
  cases n with
  | zero => simp at hy
  | succ k =>
    rcases le_total ‖y‖ 1 with h | h
    · exact le_max_of_le_left h
    apply le_max_of_le_right
    apply le_of_mul_le_mul_right _ (pow_pos (zero_lt_one.trans_le h) k)
    rw [← pow_succ', ← norm_pow, eq_neg_of_add_eq_zero_right hy, norm_neg, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro i _
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h (Nat.le_of_lt_succ i.isLt)) (norm_nonneg _)

theorem all_roots_near (hc : ∀ i, AnalyticAt ℂ (c i) p)
    (ht : ∀ x, c (Fin.last n) x = 1) {B : V × ℂ → Prop}
    (h : ∀ y, polynomialFamily c (p,y) = 0 → ∀ᶠ z in 𝓝 (p,y), B z) :
    ∀ᶠ x in 𝓝 p, ∀ y, polynomialFamily c (x,y) = 0 → B (x,y) := by
  let M := fun x => max 1 (∑ i : Fin n, ‖c i.castSucc x‖)
  have hs (s : Finset (Fin n)) : ContinuousAt (fun x => ∑ i ∈ s, ‖c i.castSucc x‖) p := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact continuousAt_const
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hc i.castSucc).continuousAt.norm.add ih
  have hM : ContinuousAt M p := continuousAt_const.max (hs _)
  let K := closedBall (0 : ℂ) (M p + 1)
  let U : Set (V × ℂ) := {z | polynomialFamily c z = 0 → B z}
  have hsub : {p} ×ˢ K ⊆ interior U := by
    rintro ⟨x,y⟩ ⟨hx,_⟩
    change x = p at hx
    subst x
    apply mem_interior_iff_mem_nhds.mpr
    by_cases hy : polynomialFamily c (p,y) = 0
    · filter_upwards [h y hy] with z hz using fun _ => hz
    · filter_upwards [(polynomialFamily_analytic c (p,y) hc).continuousAt.eventually_ne hy]
        with z hz using fun hh => (hz hh).elim
  obtain ⟨U₁,U₂,ho,_,hu,hv,hs⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_closedBall _ _) isOpen_interior hsub
  filter_upwards [ho.mem_nhds (hu (mem_singleton p)),
    hM.eventually_lt_const (show M p < M p + 1 by linarith)] with x hx hmx y hy
  have hyK : y ∈ K := by
    unfold K
    rw [ mem_closedBall, dist_zero_right]
    exact (root_bound ht x y hy).trans hmx.le
  exact (interior_subset (hs (show (x,y) ∈ U₁ ×ˢ U₂ from ⟨hx, hv hyK⟩)) : (x,y) ∈ U) hy

end Oka.FiniteMap
