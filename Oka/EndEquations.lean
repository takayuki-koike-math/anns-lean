module

public import Oka.WeakRelations

/-! Endomorphisms of the trace kernel as a linear system. The largest component bounds the multiplier. -/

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
variable {J : Type} [Fintype J] {H : J → V × ℂ → ℂ}

abbrev Index (J : Type) := J ⊕ J × J

def multiplier (c : Fin (n+1) → V → ℂ) (H : J → V × ℂ → ℂ)
    (a : Index J → V → ℂ) := lin (fun i => a (.inl i)) H / pull (branch c)

def stable (c : Fin (n+1) → V → ℂ) (H : J → V × ℂ → ℂ) (x : V) (v : Index J → ℂ) :=
  ∀ j : J, OnFibre c x (fun z =>
    ((∑ i, v (.inl i) * H i z) / branch c x) * H j z = ∑ i, v (.inr (j,i)) * H i z)

def row (c : Fin (n+1) → V → ℂ) (H : J → V × ℂ → ℂ) (j : J) :
    Index J → V × ℂ → ℂ :=
  Sum.elim (fun i => H i * H j) (fun k =>
    if k.1 = j then pull (fun x => -(branch c x)) * H k.2 else 0)

omit [NormedAddCommGroup V] [NormedSpace ℂ V] in
theorem row_eq (c : Fin (n+1) → V → ℂ) (H : J → V × ℂ → ℂ) (j : J)
    (z : V × ℂ) (v : Index J → ℂ) :
    (∑ i, row c H j i z * v i) = (∑ i, v (.inl i) * H i z) * H j z -
      branch c z.1 * ∑ i, v (.inr (j,i)) * H i z := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  have he (k : J) :
      (∑ i, row c H j (.inr (k,i)) z * v (.inr (k,i))) =
        if k = j then -(branch c z.1 * ∑ i, v (.inr (k,i)) * H i z) else 0 := by
    by_cases hk : k = j
    · simp only [row, Sum.elim_inr,ite_eq_left hk,Pi.mul_apply,pull,Finset.mul_sum,
        ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    · simp [row,hk]
  simp only [he,Fintype.sum_ite_eq',sub_eq_add_neg]
  congr 1
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by simp only [row, Sum.elim_inl,Pi.mul_apply]; ring

theorem stable_generated [FiniteDimensional ℂ V] (hn : 0 < n) (ht : ∀ x, c (Fin.last n) x = 1)
    (hc : ∀ i, AnalyticAt ℂ (c i) p) (hH : ∀ j, WeakAt c (H j) p) :
    Generated p (stable c H) := by
  have hr (j : J) (i : Index J) : WeakAt c (row c H j i) p := by
    cases i with
    | inl i => exact (hH i).mul (hH j)
    | inr i =>
      by_cases he : i.1 = j
      · simp only [row,Sum.elim_inr,ite_eq_left he]
        exact (weak_pull c (branch_analytic hc).neg).mul (hH _)
      · simp only [row,Sum.elim_inr,ite_eq_right he]
        exact weak_const _ _ 0
  apply (Restricts.all _ (fun j => relations hn ht hc (hr j))).generated.congr
  intro x v
  apply forall_congr'
  intro j
  unfold Test OnFibre
  apply forall_congr'
  intro hb
  exact forall_congr' fun y => forall_congr' fun _ => by
    simp only [row_eq,sub_eq_zero,div_mul_eq_mul_div,div_eq_iff hb]
    rw [mul_comm (branch c x)]

theorem matrix_bound {v : J → ℂ} {t : ℂ} {b : J → J → ℂ} {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ j i, ‖b j i‖ ≤ K)
    (hz : (∀ j, v j = 0) → t = 0)
    (he : ∀ j, t * v j = ∑ i, b j i * v i) : ‖t‖ ≤ Fintype.card J * K := by
  by_cases h : ∀ j, v j = 0
  · rw [hz h,norm_zero]; positivity
  obtain ⟨k,hk⟩ := not_forall.mp h
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun i => ‖v i‖)
    ⟨k,Finset.mem_univ _⟩
  have hpos := (norm_pos_iff.mpr hk).trans_le (hj k (Finset.mem_univ _))
  apply le_of_mul_le_mul_right _ hpos
  rw [← norm_mul,he]
  apply (norm_sum_le ..).trans
  have hb' (i) (hi : i ∈ Finset.univ) : ‖b j i * v i‖ ≤ K * ‖v j‖ := by
    rw [norm_mul]
    exact mul_le_mul (hb _ _) (hj i hi) (norm_nonneg _) hK
  apply (Finset.sum_le_sum hb').trans
  simp [mul_assoc]

theorem multiplier_weak (hc : ∀ i, AnalyticAt ℂ (c i) p) (hH : ∀ j, WeakAt c (H j) p)
    {a : Index J → V → ℂ} (ha : ∀ i, AnalyticAt ℂ (a i) p)
    (hs : ∀ᶠ x in 𝓝 p, stable c H x (fun i => a i x)) :
    WeakAt c (multiplier c H a) p := by
  let K := ∑ i, (‖a i p‖+1)
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => by positivity
  have hb (i) : ∀ᶠ x in 𝓝 p, ‖a i x‖ ≤ K := by
    have hle : ‖a i p‖ + 1 ≤ K := Finset.single_le_sum (f := fun i => ‖a i p‖ + 1)
      (fun _ _ => by positivity) (Finset.mem_univ i)
    exact ((ha i).continuousAt.norm.eventually_lt_const (lt_add_one _)).mono
      (fun _ h => h.le.trans hle)
  apply divide_of_bound hc (weak_lin hH (fun i => ha (.inl i))) (Fintype.card J * K) (by positivity)
  filter_upwards [hs,Filter.eventually_all.mpr hb] with x hx hx' hd y hy
  apply matrix_bound (v := fun i => H i (x,y)) (b := fun j i => a (.inr (j,i)) x)
    hK (fun _ _ => hx' _) _ (fun j => hx j hd y hy)
  intro h
  simp [h]

end Oka.Weak
