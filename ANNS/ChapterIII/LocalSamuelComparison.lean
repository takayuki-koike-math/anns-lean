module

public import ANNS.ChapterIII.SamuelLexicalBasic
public import ANNS.ChapterIII.SamuelMapGeometry

/-! # III.2.72. Comparing the first entry of the modified invariant
of Bierstone–Milman–Temkin, §6.3 (arXiv:0905.3580).

This is numerical. The profile of the ideal is not the Hilbert–Samuel
function of the quotient. No geometric product formula is assumed here. -/

@[expose] public section
noncomputable section
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Adjusted

open CategoryTheory AlgebraicGeometry Set
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC
open scoped Classical

def cumul (f : ℕ → ℕ) (k : ℕ) := ∑ i ∈ Finset.range (k+1), f i

variable {f g : ℕ → ℕ}

/-- The first differing degree is unchanged by one cumulative sum. -/
theorem first {k : ℕ} (e : ∀ i, i < k → g i = f i) (b : g k < f k) :
    (∀ i, i < k → cumul g i = cumul f i) ∧ cumul g k < cumul f k := by
  have h (j : ℕ) (hj : j ≤ k) :
      ∑ i ∈ Finset.range j, g i = ∑ i ∈ Finset.range j, f i :=
    Finset.sum_congr rfl fun i hi => e i ((Finset.mem_range.mp hi).trans_le hj)
  refine ⟨fun i hi => h (i+1) hi,?_⟩
  rw [cumul,cumul,Finset.sum_range_succ,Finset.sum_range_succ,h k le_rfl]
  exact Nat.add_lt_add_left b _

theorem cumul_better (h : Better f g) : Better (cumul f) (cumul g) := by
  obtain ⟨k,e,b⟩ := better_iff.mp h
  exact better_iff.mpr ⟨k,first e b⟩

theorem cumul_iff : Better (cumul f) (cumul g) ↔ Better f g := by
  refine ⟨fun h => ?_,cumul_better⟩
  rcases lt_trichotomy (toLex g) (toLex f) with b|e|b
  · exact b
  · have a : g = f := toLex.injective e
    subst g
    exact (lt_irrefl _ h).elim
  exact ((not_lt_of_ge (le_of_lt (cumul_better b))) h).elim

theorem iter_iff (n : ℕ) : Better (cumul^[n] f) (cumul^[n] g) ↔ Better f g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',cumul_iff,ih]

/-- Number of distinct component dimensions, minimum component dimension,
and Hilbert–Samuel function. Values are data, without a realizability claim. -/
structure Entry where
  kinds : ℕ
  q : ℕ
  H : ℕ → ℕ

namespace Entry

def atDim (a : Entry) (d : ℕ) := cumul^[d-a.q] a.H

def higherAt (a b : Entry) (d : ℕ) : Prop :=
  b.kinds < a.kinds ∨ (a.kinds = b.kinds ∧ Better (a.atDim d) (b.atDim d))

/-- The comparison uses only a bound for two points at a time. -/
def higher (a b : Entry) : Prop := a.higherAt b (max a.q b.q)

variable {a b c : Entry} {d e : ℕ}

theorem raise_dim (h : a.q ≤ d) (u : d ≤ e) :
    a.atDim e = cumul^[e-d] (a.atDim d) := by
  unfold atDim
  rw [← Function.iterate_add_apply,show e-d+(d-a.q) = e-a.q by omega]

theorem compare_at (p : a.q ≤ d) (q : b.q ≤ d) :
    a.higherAt b d ↔ a.higher b := by
  have t : max a.q b.q ≤ d := max_le p q
  unfold higher higherAt
  rw [raise_dim (le_max_left _ _) t,raise_dim (le_max_right _ _) t,iter_iff]

theorem higher_trans (h : a.higher b) (k : b.higher c) : a.higher c := by
  let d := max (max a.q b.q) c.q
  have p : a.q ≤ d := le_trans (le_max_left _ _) (le_max_left _ _)
  have q : b.q ≤ d := le_trans (le_max_right _ _) (le_max_left _ _)
  have r : c.q ≤ d := le_max_right _ _
  apply (compare_at p r).mp
  rcases (compare_at p q).mpr h with x|⟨x,u⟩ <;>
    rcases (compare_at q r).mpr k with y|⟨y,v⟩
  · exact Or.inl (y.trans x)
  · exact Or.inl (y.symm.trans_lt x)
  · exact Or.inl (y.trans_eq x.symm)
  exact Or.inr ⟨x.trans y,u.trans v⟩

def shift (a : Entry) (m : ℕ) : Entry := ⟨a.kinds,a.q+m,cumul^[m] a.H⟩

theorem shift_dim (m : ℕ) (u : a.q+m ≤ d) : (a.shift m).atDim d = a.atDim d := by
  change cumul^[d-(a.q+m)] (cumul^[m] a.H) = cumul^[d-a.q] a.H
  rw [← Function.iterate_add_apply,show d-(a.q+m)+m = d-a.q by omega]

/-- The relative dimensions may be different at the two points. -/
theorem shift_iff (a b : Entry) (m n : ℕ) :
    (a.shift m).higher (b.shift n) ↔ a.higher b := by
  let d := max (a.q+m) (b.q+n)
  have p : a.q+m ≤ d := le_max_left _ _
  have q : b.q+n ≤ d := le_max_right _ _
  have u : a.q ≤ d := le_trans (Nat.le_add_right _ _) p
  have v : b.q ≤ d := le_trans (Nat.le_add_right _ _) q
  rw [← compare_at u v]
  change (a.shift m).higherAt (b.shift n) d ↔ _
  unfold higherAt
  rw [shift_dim m p,shift_dim n q]
  rfl

def maximal {α : Type*} (a : α → Entry) (S : Set α) : Set α :=
  {x | x ∈ S ∧ ∀ y ∈ S, ¬ (a y).higher (a x)}

theorem maximal_shift {α : Type*} (a : α → Entry) (S : Set α) (m : α → ℕ) :
    maximal (fun x => (a x).shift (m x)) S = maximal a S := by
  ext x
  simp only [maximal,mem_ofPred_eq,shift_iff]

/-- Open restriction of actual ANNS image ranks, after taking their
complement in a prescribed common ambient jet dimension function. -/
theorem open_ranks {R T : LocRingSpC} (A : FiniteIdeal R) (h : IsComplexManifold R)
    (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val] (y : T.space)
    (k q : ℕ) (ambient : ℕ → ℕ) :
    (⟨k,q,fun j => ambient j - ranks (A.pull i) y j⟩ : Entry) =
    ⟨k,q,fun j => ambient j - ranks A (i.val.base y) j⟩ := by
  rw [ranks_pull A h i y]

end Entry
end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Adjusted
