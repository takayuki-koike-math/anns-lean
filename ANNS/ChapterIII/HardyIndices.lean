module

public import ANNS.ChapterIII.HardySphere
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
public import Mathlib.Algebra.MvPolynomial.Funext

/-! # ANNS III.1. Multi-indices, multinomials and coefficient recovery on the positive orthant -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

namespace ANNS.ChapterIII.Hardy

open Filter Set Metric
open scoped Topology NNReal Classical
open MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate Pointwise
variable {ι : Type} [Fintype ι]

def indices (ι : Type) [Fintype ι] (k : ℕ) : Finset (ι → ℕ) :=
  Finset.univ.piAntidiag k

theorem mem_indices {a : ι → ℕ} {k : ℕ} : a ∈ indices ι k ↔ ∑ i, a i = k := by
  simp [indices,Finset.mem_piAntidiag]

theorem card_indices (ι : Type) [Fintype ι] (k : ℕ) :
    (indices ι k).card = (Fintype.card ι + k - 1).choose k := by
  have eq : (indices ι k).card = (Finset.univ (α := ι) |>.finsuppAntidiag k).card := by
    refine Finset.card_bij' (fun a _ ↦ Finsupp.equivFunOnFinite.symm a)
      (fun a _ ↦ Finsupp.equivFunOnFinite a) ?_ ?_ (fun a _ ↦ by simp) (fun a _ ↦ by simp)
    · intro a ha
      exact Finset.mem_finsuppAntidiag.mpr ⟨by simpa using mem_indices.mp ha,Finset.subset_univ _⟩
    · exact fun a ha ↦ mem_indices.mpr (Finset.mem_finsuppAntidiag.mp ha).1
  rw [eq,Finset.card_finsuppAntidiag_nat_eq_choose,Finset.card_univ]

def multi (a : ι → ℕ) : ℕ := Nat.multinomial Finset.univ a

theorem multi_pos (a : ι → ℕ) : 0 < multi a := Nat.multinomial_pos _ _

theorem multinomial {R : Type} [CommSemiring R] (x : ι → R) (k : ℕ) :
    (∑ i, x i) ^ k = ∑ a ∈ indices ι k, (multi a : R) * ∏ i, x i ^ a i :=
  Finset.sum_pow_eq_sum_piAntidiag _ _ _

section Polynomial
open MvPolynomial
variable {R : Type} [CommRing R]
def finitePoly (T : Finset (ι → ℕ)) (c : (ι → ℕ) → R) : MvPolynomial ι R :=
  ∑ a ∈ T, monomial (Finsupp.equivFunOnFinite.symm a) (c a)

theorem eval_finitePoly (T : Finset (ι → ℕ)) (c : (ι → ℕ) → R) (x : ι → R) :
    eval x (finitePoly T c) = ∑ a ∈ T, c a * ∏ i, x i ^ a i := by
  rw [finitePoly,map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [eval_monomial,Finsupp.prod_fintype _ _ (by simp)]
  simp

theorem coeff_finitePoly (T : Finset (ι → ℕ)) (c : (ι → ℕ) → R)
    {a : ι → ℕ} (ha : a ∈ T) :
    (finitePoly T c).coeff (Finsupp.equivFunOnFinite.symm a) = c a := by
  rw [finitePoly,MvPolynomial.coeff_sum,Finset.sum_eq_single_of_mem a ha]
  · simp [coeff_monomial]
  · intro b _ hb
    simp [coeff_monomial,hb]

theorem recover_coefficients (T : Finset (ι → ℕ)) (c d : (ι → ℕ) → ℝ)
    (h : ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) →
      ∑ a ∈ T, c a * ∏ i, x i ^ a i = ∑ a ∈ T, d a * ∏ i, x i ^ a i)
    {a : ι → ℕ} (ha : a ∈ T) : c a = d a := by
  have e : finitePoly T c = finitePoly T d := by
    apply funext_set (fun _ ↦ Ioi 0) (fun _ ↦ Set.Ioi_infinite _)
    intro x hx
    rw [eval_finitePoly,eval_finitePoly]
    exact h x fun i ↦ (show 0 < x i from hx i (mem_univ _)).le
  rw [← coeff_finitePoly T c ha,e,coeff_finitePoly T d ha]

end Polynomial

end ANNS.ChapterIII.Hardy
