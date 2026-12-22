module

public import ANNS.ChapterI.RootContinuity
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
public import Mathlib.RingTheory.Polynomial.Vieta

/-! # ANNS III.2.55. Analytic power sums of the roots of a monic polynomial

Vieta's formula and the fundamental theorem of symmetric polynomials
give analyticity across multiple roots, without choosing continuous branches.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

namespace ANNS.ChapterIII.Triangulations.WeierstrassLift

open ANNS.RootContinuity MvPolynomial

variable {n : ℕ}

/-- An arbitrary enumeration, with multiplicity. -/
def roots (a : Fin n → ℂ) : Fin n → ℂ := (coefficients_surjective a).choose

theorem coefficients_roots (a : Fin n → ℂ) : coefficients (roots a) = a :=
  (coefficients_surjective a).choose_spec

private theorem elementary_roots (a : Fin n → ℂ) (i : Fin n) :
    aeval (roots a) (esymm (Fin n) ℂ (i.val + 1)) =
      a ⟨n - (i.val + 1), by omega⟩ / (-1 : ℂ) ^ (i.val + 1) := by
  let j : Fin n := ⟨n - (i.val + 1), by omega⟩
  let m := (Finset.univ : Finset (Fin n)).val.map (roots a)
  have hm : m.card = n := by simp [m]
  have hj : n - j.val = i.val + 1 := by dsimp [j]; omega
  have hv := m.prod_X_sub_C_coeff (k := j.val) (by rw [hm]; exact j.isLt.le)
  rw [hm, hj] at hv
  have hp : (m.map (fun t => Polynomial.X - Polynomial.C t)).prod =
      rootPolynomial (roots a) := by
    unfold m
    rw [Multiset.map_map]
    rfl
  rw [hp] at hv
  change coefficients (roots a) j = _ at hv
  rw [coefficients_roots] at hv
  rw [aeval_esymm_eq_multiset_esymm, eq_div_iff (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)),
    mul_comm]
  exact hv.symm

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    {V : Type} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  {a : V → Fin n → ℂ} {y : V}

private theorem analytic_eval (ha : ∀ i, AnalyticAt 𝕜 (fun t => a t i) y)
    (P : MvPolynomial (Fin n) ℂ) :
    AnalyticAt 𝕜 (fun t => aeval (a t) P) y := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [aeval_C]; exact analyticAt_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p j hp => simp only [map_mul, aeval_X]; exact hp.mul (ha j)

/-- Any symmetric polynomial in the roots varies analytically with the coefficients. -/
theorem analytic_symmetric_roots (ha : ∀ i, AnalyticAt 𝕜 (fun t => a t i) y)
    (P : MvPolynomial (Fin n) ℂ) (hP : P.IsSymmetric) :
    AnalyticAt 𝕜 (fun t => aeval (roots (a t)) P) y := by
  obtain ⟨Q, hQ⟩ := (esymmAlgHom_fin_bijective ℂ n).2 ⟨P, hP⟩
  have he : aeval (fun i : Fin n => esymm (Fin n) ℂ (i.val + 1)) Q = P :=
    (esymmAlgHom_apply Q).symm.trans (congrArg Subtype.val hQ)
  rw [← he]
  simp only [comp_aeval_apply, elementary_roots]
  apply analytic_eval _ Q
  intro i
  have hd : AnalyticAt 𝕜 (fun _ : V => (-1 : ℂ) ^ (i.val + 1)) y := analyticAt_const
  exact (ha ⟨n - (i.val + 1), by omega⟩).div hd (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

/-- All power sums, including the zeroth one, count roots with multiplicity. -/
theorem analytic_moment (ha : ∀ i, AnalyticAt 𝕜 (fun t => a t i) y) (k : ℕ) :
    AnalyticAt 𝕜 (fun t => ∑ i, roots (a t) i ^ k) y := by
  simpa only [psum, map_sum, map_pow, aeval_X] using
    analytic_symmetric_roots ha _ (psum_isSymmetric (Fin n) ℂ k)

end ANNS.ChapterIII.Triangulations.WeierstrassLift
