module

public import ANNS.ChapterI.Diophantine
public import Mathlib.NumberTheory.Transcendental.Liouville.Residual
public import Mathlib.Topology.Algebra.Module.Cardinality
public import Mathlib.Topology.Separation.GDelta
public import Mathlib.Topology.Baire.LocallyCompactRegular

/-! # ANNS Mini-Exercise I.1.7

The Appendix (pp. 788–789) uses factorial-series Liouville approximations.
We reuse mathlib's stronger residual-set theorem for Liouville numbers and prove
that their approximation property contradicts ANNS Definition I.1.6.
The particular factorial-series encoding from the Appendix is not formalized here.
-/

@[expose] public section

namespace ANNS.ChapterI

/-- Arbitrarily high-order rational approximation excludes the ANNS Diophantine condition. -/
theorem not_diophantine_of_liouville {α : ℝ} (hα : Liouville α) : ¬ Diophantine α := by
  rintro ⟨C, hC, τ, _, hbound⟩
  obtain ⟨m, hm⟩ := exists_nat_gt τ
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / C) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨a, q, hq, _, happ⟩ := hα (m + 1 + k)
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hqone : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hqtwo : (2 : ℝ) ≤ q := by exact_mod_cast (show 2 ≤ q by omega)
  have hpow : 1 / C < (q : ℝ)^k := hk.trans_le (by gcongr)
  have hCpow : 1 < C * (q : ℝ)^k := (div_lt_iff₀ hC).mp hpow |>.trans_eq (mul_comm _ _)
  have hlow : C ≤ (q : ℝ)^m * |(q : ℝ)*α-a| := by
    have hn : (0 : ℕ) < q.toNat := by omega
    have hb := hbound q.toNat hn a
    have hcast : (q.toNat : ℝ) = q := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    rw [hcast] at hb
    have hle := (div_le_iff₀ (Real.rpow_pos_of_pos hqpos τ)).mp hb
    calc
      C ≤ |(q : ℝ)*α-a| * (q : ℝ)^τ := hle
      _ ≤ |(q : ℝ)*α-a| * (q : ℝ)^m := by
        gcongr
        exact (Real.rpow_le_rpow_of_exponent_le hqone hm.le).trans_eq (Real.rpow_natCast _ _)
      _ = (q : ℝ)^m * |(q : ℝ)*α-a| := mul_comm _ _
  have hnorm : |(q : ℝ)*α-a| = (q : ℝ)*|α-(a : ℝ)/q| := by
    calc
      |(q : ℝ)*α-a| = |(q : ℝ)*(α-(a : ℝ)/q)| := by congr 1; field_simp
      _ = |(q : ℝ)| * |α-(a : ℝ)/q| := abs_mul _ _
      _ = (q : ℝ)*|α-(a : ℝ)/q| := by rw [abs_of_pos hqpos]
  have hsmall : (q : ℝ)^m * |(q : ℝ)*α-a| * (q : ℝ)^k < 1 := by
    have hh := (lt_div_iff₀ (pow_pos hqpos (m+1+k))).mp happ
    rw [hnorm]
    convert hh using 1; ring
  have hmul := mul_le_mul_of_nonneg_right hlow (pow_nonneg hqpos.le k)
  exact (not_lt_of_ge (hCpow.le.trans hmul)) hsmall

/-- The set of Liouville numbers is uncountable, using mathlib's Baire-category proof. -/
theorem liouville_uncountable : ¬ Set.Countable {α : ℝ | Liouville α} := by
  intro hc
  have hcompl := residual_of_dense_Gδ hc.isGδ_compl (hc.dense_compl (𝕜 := ℝ))
  obtain ⟨x, hx, hnx⟩ := (dense_of_mem_residual
    (eventually_residual_liouville.and hcompl)).nonempty
  exact hnx hx

/-- ANNS Mini-Exercise I.1.7: uncountably many irrational reals are not Diophantine. -/
theorem mini_exercise_1_7 :
    ¬ Set.Countable {α : ℝ | Irrational α ∧ ¬ Diophantine α} := by
  intro hc
  apply liouville_uncountable
  apply hc.mono
  intro α h
  exact ⟨h.irrational, not_diophantine_of_liouville h⟩

end ANNS.ChapterI
