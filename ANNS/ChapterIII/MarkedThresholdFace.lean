module

public import ANNS.ChapterIII.MonomialPairSchedule

/-! # ANNS III.2.71–72. Small faces detecting a marked monomial -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked

open Set
open scoped Classical
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial

set_option maxRecDepth 5400
namespace Threshold
variable {ι : Type} {E : Faces ι} {F : Faces (Option ι)} {u : ι → ℕ}
    {i : ι} {C D : Finset ι} {m n k d N p q : ℕ}

/-- An incidence subset with enough weight to serve as a centre. -/
structure Eligible (E : Faces ι) (u : ι → ℕ) (m : ℕ) (C : Finset ι) : Prop where
  occurs : ∃ s ∈ E, (C : Set ι) ⊆ s
  small : C.card ≤ m
  weight : m ≤ ∑ i ∈ C, u i

theorem Eligible.nonempty (h : Eligible E u m C) (hm : 0 < m) : C.Nonempty := by
  by_contra e
  have v := h.weight
  rw [Finset.not_nonempty_iff_eq_empty.mp e,Finset.sum_empty] at v
  exact hm.not_ge v

theorem small_subset (h : m ≤ ∑ i ∈ C, u i) :
    ∃ D ⊆ C, D.card ≤ m ∧ m ≤ ∑ i ∈ D, u i := by
  induction C using Finset.induction_on generalizing m with
  | empty =>
    rw [Finset.sum_empty] at h
    exact ⟨∅,Finset.Subset.refl _,by simp,by simpa using h⟩
  | @insert i C hi ih =>
    rw [Finset.sum_insert hi] at h
    by_cases v : m ≤ ∑ j ∈ C, u j
    · obtain ⟨D,r,a,b⟩ := ih v
      exact ⟨D,r.trans (Finset.subset_insert _ _),a,b⟩
    have t : m - u i ≤ ∑ j ∈ C, u j := by omega
    obtain ⟨D,r,a,b⟩ := ih t
    have k : i ∉ D := fun e => hi (r e)
    refine ⟨insert i D,Finset.insert_subset_insert i r,?_,?_⟩
    · rw [Finset.card_insert_of_notMem k]
      omega
    rw [Finset.sum_insert k]
    omega

theorem exists_eligible {s : Set ι} (hs : s ∈ E) (v : (D : Set ι) ⊆ s)
    (h : m ≤ ∑ i ∈ D, u i) : ∃ C, Eligible E u m C := by
  obtain ⟨C,w,a,b⟩ := small_subset h
  exact ⟨C,⟨s,hs,(show (C : Set ι) ⊆ D from w).trans v⟩,a,b⟩

/-- Strict transforms retain their exponents. Divide out the weight of the
mark from the new exceptional coordinate. -/
def divideAt (C : Finset ι) (u : ι → ℕ) (m : ℕ) : Option ι → ℕ
  | some i => u i
  | none => (∑ i ∈ C, u i) - m

end Threshold

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
