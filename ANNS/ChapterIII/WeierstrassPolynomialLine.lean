module

public import ANNS.ChapterIII.WeierstrassPolynomialBasic
public import Mathlib.Tactic.Ring

/-! # A direction with constant nonzero leading coefficient

Writing the line parameter as the reciprocal of a positive variable turns
the comparison at infinity into a comparison of continuous functions at zero.
This also covers constant polynomials and does not use finite dimensionality.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open Filter Topology Polynomial
open scoped Classical
namespace ANNS.ChapterIII.Triangulations.WeierstrassLift

private def scaledEval (P : Polynomial ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n+1), P.coeff k * s^(n-k)

private theorem scaledEval_zero (P : Polynomial ℝ) (n : ℕ) :
    scaledEval P n 0 = P.coeff n := by
  unfold scaledEval
  rw [Finset.sum_eq_single n]
  · rw [Nat.sub_self,pow_zero,mul_one]
  · intro k hk hne
    have hkn := Finset.mem_range.mp hk
    rw [zero_pow (show n-k ≠ 0 by omega),mul_zero]
  · intro hn
    exact (hn (Finset.mem_range.mpr (Nat.lt_succ_self n))).elim

private theorem scaledEval_inv {P : Polynomial ℝ} {n : ℕ} {s : ℝ}
    (hp : P.natDegree ≤ n) (hs : s ≠ 0) :
    scaledEval P n s = s^n * P.eval s⁻¹ := by
  have he : P.eval s⁻¹ = ∑ k ∈ Finset.range (n+1), P.coeff k * s⁻¹ ^ k := by
    rw [eval_eq_sum_range]
    refine Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hp 1)) ?_
    intro k _ hk
    have ht : P.natDegree < k := by
      rw [Finset.mem_range] at hk
      omega
    rw [coeff_eq_zero_of_natDegree_lt ht,zero_mul]
  rw [scaledEval,he,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hpow : s^(n-k) * s^k = s^n := by rw [← pow_add,Nat.sub_add_cancel hk']
  calc
    P.coeff k * s^(n-k) = P.coeff k * s^(n-k) * (s^k * (s^k)⁻¹) := by
      rw [mul_inv_cancel₀ (pow_ne_zero _ hs),mul_one]
    _ = s^n * (P.coeff k * s⁻¹ ^ k) := by rw [inv_pow,← hpow]; ring

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}

/-- Comparing at any common degree bound handles a possible degree increase
under translation before identifying the coefficient at the actual degree. -/
private theorem line_coeff {Q : E → Polynomial ℝ} {P : Polynomial ℝ} {n : ℕ} {v x : E}
    (hq : ∀ y t, (Q y).eval t = f (t • y))
    (hc : ∀ k, Continuous (fun y => (Q y).coeff k))
    (hp : ∀ t : ℝ, P.eval t = f (x + t • v))
    (hd : ∀ y, (Q y).natDegree ≤ n) (hd' : P.natDegree ≤ n) :
    P.coeff n = (Q v).coeff n := by
  let g (s : ℝ) := v + s • x
  have hg : Continuous g := continuous_const.add (continuous_id.smul continuous_const)
  have hl : Continuous (scaledEval P n) := by
    unfold scaledEval
    exact continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_id.pow _)
  have hr : Continuous (fun s => scaledEval (Q (g s)) n s) := by
    unfold scaledEval
    exact continuous_finsetSum _ fun k _ => ((hc k).comp hg).mul (continuous_id.pow _)
  have he : scaledEval P n 0 = scaledEval (Q (g 0)) n 0 := by
    apply tendsto_nhds_unique_of_eventuallyEq
      ((hl.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))))
      ((hr.tendsto 0).mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : s ≠ 0 := (show 0 < s from hs).ne'
    rw [scaledEval_inv hd' hs',scaledEval_inv (hd (g s)) hs',hp,hq]
    have eq : s⁻¹ • g s = x + s⁻¹ • v := by
      unfold g
      rw [smul_add,smul_smul,inv_mul_cancel₀ hs',one_smul,add_comm]
    rw [eq]
  simpa only [scaledEval_zero,g,zero_smul,add_zero] using he

private theorem top_coeff {P : Polynomial ℝ} (hp : P ≠ 0) :
    P.coeff P.natDegree ≠ 0 := by
  change P.leadingCoeff ≠ 0
  exact leadingCoeff_ne_zero.mpr hp

/-- One nonzero direction works for all parallel affine lines. -/
theorem poly_direction [Nontrivial E] (hf : IsRealPolynomial f) (hn : ∃ x, f x ≠ 0) :
    ∃ (v : E) (n : ℕ) (c : ℝ), v ≠ 0 ∧ c ≠ 0 ∧
      ∀ (x : E) (P : Polynomial ℝ), (∀ t : ℝ, P.eval t = f (x + t • v)) →
        P.natDegree ≤ n ∧ P.coeff n = c := by
  obtain ⟨Q,N,hq,hc,hd⟩ := hf.expand (0 : E →L[ℝ] E) (ContinuousLinearMap.id ℝ E)
  have hline (y : E) (t : ℝ) : (Q y).eval t = f (t • y) := by
    simpa using hq y t
  have hcont (k : ℕ) : Continuous (fun y => (Q y).coeff k) := (hc k).continuous
  let A := (Finset.range (N+1)).filter fun k => ∃ y, Q y ≠ 0 ∧ (Q y).natDegree = k
  have mem (y : E) (hy : Q y ≠ 0) : (Q y).natDegree ∈ A :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hd y)),y,hy,rfl⟩
  obtain ⟨y,hy⟩ := hn
  have hy' : Q y ≠ 0 := by
    intro h
    have e := hline y 1
    rw [h,eval_zero,one_smul] at e
    exact hy e.symm
  have hA : A.Nonempty := ⟨_,mem y hy'⟩
  let n := A.max' hA
  obtain ⟨w,hw,hw'⟩ := (Finset.mem_filter.mp (Finset.max'_mem A hA)).2
  have hmax (z : E) : (Q z).natDegree ≤ n := by
    by_cases hz : Q z = 0
    · simp [hz]
    exact Finset.le_max' A _ (mem z hz)
  have hex : ∃ v : E, v ≠ 0 ∧ (Q v).coeff n ≠ 0 := by
    have hne : (Q w).coeff n ≠ 0 := by
      change (Q w).coeff (A.max' hA) ≠ 0
      rw [← hw']
      exact top_coeff hw
    by_cases h : w = 0
    · rw [h] at hne
      obtain ⟨u,hu⟩ := exists_ne (0 : E)
      have hpath : Continuous (fun t : ℝ => t • u) := continuous_id.smul continuous_const
      have h0 : (Q ((0 : ℝ) • u)).coeff n ≠ 0 := by rwa [zero_smul]
      have he : ∀ᶠ t in 𝓝 (0 : ℝ), (Q (t • u)).coeff n ≠ 0 :=
        ((hcont n).comp hpath).continuousAt.eventually_ne h0
      obtain ⟨t,ht,ht'⟩ := ((show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin).and
        (he.filter_mono nhdsWithin_le_nhds)).exists
      exact ⟨t • u,smul_ne_zero ht.ne' hu,ht'⟩
    exact ⟨w,h,hne⟩
  obtain ⟨v,hv,hc'⟩ := hex
  refine ⟨v,n,(Q v).coeff n,hv,hc',?_⟩
  intro x P hp
  have hdeg : P.natDegree ≤ n := by
    by_contra hnot
    have hl : n < P.natDegree := lt_of_not_ge hnot
    have hp' : P ≠ 0 := by
      intro h
      rw [h,natDegree_zero] at hl
      exact (Nat.not_lt_zero _ hl)
    have eq := line_coeff hline hcont hp (fun z => (hmax z).trans hl.le) le_rfl
    exact top_coeff hp' (eq.trans (coeff_eq_zero_of_natDegree_lt ((hmax v).trans_lt hl)))
  exact ⟨hdeg,line_coeff hline hcont hp hmax hdeg⟩

end ANNS.ChapterIII.Triangulations.WeierstrassLift
