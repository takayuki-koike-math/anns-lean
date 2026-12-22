module

public import ANNS.ChapterIII.WeierstrassMoments
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Eval.Degree

/-! # Polynomial functions built from real linear forms

Line restriction has a uniform degree bound. The coefficients are
polynomial functions of the parameters, including varying directions.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open scoped Classical
namespace ANNS.ChapterIII.Triangulations.WeierstrassLift

section Elementary
open ANNS.RootContinuity MvPolynomial
variable {n : ℕ}

theorem polynomial_elementary_roots (a : Fin n → ℂ) (i : Fin n) :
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

end Elementary

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

inductive IsRealPolynomial : (E → ℝ) → Prop
  | const (c : ℝ) : IsRealPolynomial (fun _ => c)
  | linear (L : E →L[ℝ] ℝ) : IsRealPolynomial (fun x => L x)
  | add {f g : E → ℝ} (hf : IsRealPolynomial f) (hg : IsRealPolynomial g) : IsRealPolynomial (fun x => f x + g x)
  | mul {f g : E → ℝ} (hf : IsRealPolynomial f) (hg : IsRealPolynomial g) : IsRealPolynomial (fun x => f x * g x)

namespace IsRealPolynomial

variable {α : Type} {f : E → ℝ}

theorem analyticAt (hf : IsRealPolynomial f) (x : E) : AnalyticAt ℝ f x := by
  induction hf with
  | const => exact analyticAt_const
  | linear L => exact L.analyticAt _
  | add _ _ h k => exact h.add k
  | mul _ _ h k => exact h.mul k

theorem continuous (hf : IsRealPolynomial f) : Continuous f :=
  continuous_iff_continuousAt.mpr fun x => (hf.analyticAt x).continuousAt

theorem comp (hf : IsRealPolynomial f) (L : V →L[ℝ] E) : IsRealPolynomial (fun x => f (L x)) := by
  induction hf with
  | const c => exact const c
  | linear M => exact linear (M.comp L)
  | add _ _ h k => exact h.add k
  | mul _ _ h k => exact h.mul k

theorem sum (s : Finset α) {f : α → E → ℝ} (h : ∀ i ∈ s, IsRealPolynomial (f i)) :
    IsRealPolynomial (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const _
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h _ (Finset.mem_insert_self _ _)).add (ih fun i hi => h _ (Finset.mem_insert_of_mem hi))

theorem prod (s : Finset α) {f : α → E → ℝ} (h : ∀ i ∈ s, IsRealPolynomial (f i)) :
    IsRealPolynomial (fun x => ∏ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact const _
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h _ (Finset.mem_insert_self _ _)).mul (ih fun i hi => h _ (Finset.mem_insert_of_mem hi))

theorem pow (hf : IsRealPolynomial f) (n : ℕ) : IsRealPolynomial (fun x => f x ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact const _
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

open Polynomial

theorem expand_affine (hf : IsRealPolynomial f) (L M : V →L[ℝ] E) (l m : E) :
    ∃ (P : V → Polynomial ℝ) (n : ℕ),
      (∀ x t, (P x).eval t = f ((L x + l) + t • (M x + m))) ∧
      (∀ k, IsRealPolynomial (fun x => (P x).coeff k)) ∧ ∀ x, (P x).natDegree ≤ n := by
  induction hf with
  | const c =>
    exact ⟨fun _ => C c,0,fun _ _ => eval_C,fun k => const _,fun _ => (natDegree_C _).le⟩
  | linear A =>
    let a x := A (L x + l)
    let b x := A (M x + m)
    have ha : IsRealPolynomial a := by
      simp only [a,map_add]
      exact (linear (A.comp L)).add (const _)
    have hb : IsRealPolynomial b := by
      simp only [b,map_add]
      exact (linear (A.comp M)).add (const _)
    refine ⟨fun x => C (a x) + C (b x) * X,1,?_,?_,?_⟩
    · intro x t
      simp only [eval_add,eval_mul,eval_C,eval_X,a,b,map_add,map_smul,smul_eq_mul]
      rw [mul_comm]
    · intro k
      cases k with
      | zero => simpa only [coeff_add,coeff_C_zero,coeff_mul_X_zero,add_zero] using ha
      | succ k =>
        simp only [coeff_add,coeff_mul_X,coeff_C,Nat.succ_ne_zero,ite_false,zero_add]
        by_cases hk : k = 0
        · simpa only [hk,ite_true] using hb
        simp only [hk,ite_false]
        exact const _
    intro x
    apply le_trans (natDegree_add_le _ _)
    exact max_le (by simp)
      ((natDegree_mul_le).trans (by simp))
  | add _ _ ih jh =>
    obtain ⟨P,n,hp,ha,hn⟩ := ih
    obtain ⟨Q,d,hq,hb,hd⟩ := jh
    refine ⟨fun x => P x + Q x,max n d,?_,?_,fun x =>
      (natDegree_add_le _ _).trans (max_le_max (hn x) (hd x))⟩
    · intro x t
      rw [eval_add,hp,hq]
    intro k
    simp only [coeff_add]
    exact (ha k).add (hb k)
  | mul _ _ ih jh =>
    obtain ⟨P,n,hp,ha,hn⟩ := ih
    obtain ⟨Q,d,hq,hb,hd⟩ := jh
    refine ⟨fun x => P x * Q x,n+d,?_,?_,fun x =>
      natDegree_mul_le.trans (Nat.add_le_add (hn x) (hd x))⟩
    · intro x t
      rw [eval_mul,hp,hq]
    intro k
    simp only [coeff_mul]
    exact sum _ (f := fun (ij : ℕ × ℕ) x => (P x).coeff ij.1 * (Q x).coeff ij.2)
      (fun ij _ => (ha _).mul (hb _))

theorem expand (hf : IsRealPolynomial f) (L M : V →L[ℝ] E) :
    ∃ (P : V → Polynomial ℝ) (n : ℕ), (∀ x t, (P x).eval t = f (L x + t • M x)) ∧
      (∀ k, IsRealPolynomial (fun x => (P x).coeff k)) ∧ ∀ x, (P x).natDegree ≤ n := by
  simpa only [add_zero] using hf.expand_affine L M 0 0

end IsRealPolynomial

end ANNS.ChapterIII.Triangulations.WeierstrassLift
