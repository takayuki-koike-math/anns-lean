module

public import Oka.Interpolation
public import Mathlib.FieldTheory.Separable

/-! Lagrange interpolation after multiplication by the derivative. No labelling or choice of analytic root branches is needed. -/

@[expose] public section
noncomputable section
open Set Filter Polynomial
open scoped Topology ContDiff Classical
namespace Oka.Weak
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open Second FiniteMap

def numerator (p : ℂ[X]) (h : ℂ → ℂ) : ℂ[X] :=
  ∑ y ∈ p.roots.toFinset, C (h y) * (p /ₘ (X-C y))

theorem quotient_root {p : ℂ[X]} {y : ℂ} (hy : p.eval y = 0) :
    (X-C y) * (p /ₘ (X-C y)) = p := by
  have h := modByMonic_add_div p (X-C y)
  rw [modByMonic_X_sub_C_eq_C_eval,hy,map_zero,zero_add] at h
  exact h

theorem numerator_eval {p : ℂ[X]} (hp : p ≠ 0) (h : ℂ → ℂ) {y : ℂ} (hy : p.eval y = 0) :
    (numerator p h).eval y = (derivative p).eval y * h y := by
  have he := congrArg (fun f => Polynomial.eval y (derivative f)) (quotient_root hy)
  simp only [derivative_mul,derivative_X_sub_C,eval_add,eval_mul,one_mul,
    eval_sub,eval_X,eval_C,sub_self,zero_mul,add_zero] at he
  rw [numerator, eval_finsetSum, Finset.sum_eq_single_of_mem y
    (Multiset.mem_toFinset.mpr ((mem_roots hp).mpr hy)),eval_mul,eval_C,he,mul_comm]
  intro t ht hne
  have ht' : p.eval t = 0 := (mem_roots hp).mp (Multiset.mem_toFinset.mp ht)
  have hh := congrArg (Polynomial.eval y) (quotient_root ht')
  rw [eval_mul,eval_sub,eval_X,eval_C,hy,mul_eq_zero,or_iff_right
    (sub_ne_zero.mpr hne.symm)] at hh
  rw [eval_mul,hh,mul_zero]

theorem numerator_degree (p : ℂ[X]) (h : ℂ → ℂ) :
    (numerator p h).natDegree ≤ p.natDegree - 1 := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply (natDegree_C_mul_le ..).trans
  rw [natDegree_divByMonic _ (monic_X_sub_C _),natDegree_X_sub_C]

theorem numerator_unique {p q : ℂ[X]} (hp : p.Separable) (hd : 0 < p.natDegree)
    (hq : q.natDegree < p.natDegree) {h : ℂ → ℂ}
    (he : ∀ y, p.eval y = 0 → q.eval y = (derivative p).eval y * h y) :
    numerator p h = q := by
  have hdiv : p ∣ derivative p * (numerator p h - q) := by
    apply (isRoot_of_isRoot_iff_dvd_derivative_mul hp.ne_zero).mp
    intro y hy
    rw [IsRoot.def,eval_sub,numerator_eval hp.ne_zero h hy,he y hy,sub_self]
  have hcop : IsCoprime p (derivative p) := hp
  apply sub_eq_zero.mp
  by_contra hn
  have hh := (natDegree_le_of_dvd (hcop.dvd_of_dvd_mul_left hdiv) hn).trans
    (natDegree_sub_le ..)
  have := numerator_degree p h
  omega

theorem numerator_bound {p : ℂ[X]} (hp : p ≠ 0) (h : ℂ → ℂ) {M R K : ℝ}
    (hm : 0 ≤ M) (hr : 0 ≤ R) (hk : 0 ≤ K)
    (hb : ∀ y, p.eval y = 0 → ‖h y‖ ≤ M ∧ ‖y‖ ≤ R)
    (hc : ∀ i ≤ p.natDegree, ‖p.coeff i‖ ≤ K) (j : ℕ) :
    ‖(numerator p h).coeff j‖ ≤ p.natDegree *
      (M * ∑ i ∈ Finset.Icc (j+1) p.natDegree, R ^ (i-(j+1)) * K) := by
  let B := ∑ i ∈ Finset.Icc (j+1) p.natDegree, R ^ (i-(j+1)) * K
  have hB : 0 ≤ B := Finset.sum_nonneg (fun i _ => by positivity)
  have hle (y) (hy : y ∈ p.roots.toFinset) : ‖h y * (p /ₘ (X-C y)).coeff j‖ ≤ M * B := by
    obtain ⟨hh,hy'⟩ := hb y ((mem_roots hp).mp (Multiset.mem_toFinset.mp hy))
    rw [norm_mul,coeff_divByMonic_X_sub_C]
    apply mul_le_mul hh _ (norm_nonneg _) hm
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro i hi
    rw [norm_mul,norm_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hy' _) (hc i (Finset.mem_Icc.mp hi).2)
      (norm_nonneg _) (by positivity)
  simp only [numerator,AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,coeff_C_mul]
  apply (norm_sum_le ..).trans
  apply (Finset.sum_le_sum hle).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (p.roots.toFinset_card_le.trans (card_roots' p))) (mul_nonneg hm hB)

end Oka.Weak
