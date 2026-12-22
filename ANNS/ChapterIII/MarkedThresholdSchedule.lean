module

public import ANNS.ChapterIII.MarkedThresholdDrop

/-! # ANNS III.2.71–72. A finite sequence of strata independent of the new incidences -/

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

def Below (E : Faces ι) (u : ι → ℕ) (m : ℕ) : Prop :=
  ∀ s ∈ E, ∀ D : Finset ι, (D : Set ι) ⊆ s → (∑ i ∈ D, u i) < m

theorem below_iff : Below E u m ↔ ∀ C, ¬ Eligible E u m C := by
  constructor
  · intro h C c
    obtain ⟨s,hs,w⟩ := c.occurs
    exact (h _ hs C w).not_ge c.weight
  intro h s hs D v
  by_contra! t
  obtain ⟨C,w⟩ := exists_eligible hs v t
  exact h C w

inductive Schedule : {ι : Type} → Faces ι → (ι → ℕ) → ℕ → ℕ → Prop
  | finish {ι : Type} {E : Faces ι} {u : ι → ℕ} {m : ℕ} (h : Below E u m) :
      Schedule E u m 0
  | step {ι : Type} {E : Faces ι} {u : ι → ℕ} {m k : ℕ}
      (C : Finset ι) (c : Eligible E u m C) (h : ∀ i ∈ C, divideAt C u m none < u i)
      (next : Schedule (possible E C) (divideAt C u m) m k) :
      Schedule E u m (k+1)

theorem bounded_schedule (hm : 0 < m) (N p : ℕ) :
    ∀ {ι : Type} [Finite ι] {E : Faces ι} {u : ι → ℕ},
      (∀ i, u i ≤ N) → Bounded E u m N p → ∃ k, Schedule E u m k := by
  induction p with
  | zero =>
    intro ι _ E u v b
    exact ⟨0,.finish (below_iff.mpr (fun C c => (c.priority_pos hm).not_ge (b _ c)))⟩
  | succ p ih =>
    suffices ∀ q : ℕ, ∀ {ι : Type} [Finite ι] {E : Faces ι} {u : ι → ℕ},
        (∀ i, u i ≤ N) → Bounded E u m N (p+1) →
        (topFaces E u m N (p+1)).ncard = q → ∃ k, Schedule E u m k by
      intro ι _ E u v b
      exact this _ v b rfl
    intro q
    induction q using Nat.strong_induction_on with
    | ind q hq =>
      intro ι _ E u v b e
      by_cases h : Bounded E u m N p
      · exact ih v h
      unfold Bounded at h
      push Not at h
      obtain ⟨C,c,h⟩ := h
      have t := possible_refines E C
      have d := b.drop v c h t
      rw [e] at d
      obtain ⟨k,w⟩ := hq _ d (b.weights v hm c h) (b.after v c h t) rfl
      exact ⟨k+1,.step C c (fun _ => b.exceptional v c h) w⟩

theorem schedule [Finite ι] (E : Faces ι) (u : ι → ℕ) (hm : 0 < m) :
    ∃ k, Schedule E u m k := by
  let _ := Fintype.ofFinite ι
  let _ : Finite (Finset ι) := Finite.of_injective (fun C : Finset ι => (C : Set ι)) Finset.coe_injective
  let _ := Fintype.ofFinite (Finset ι)
  let N := ∑ i, u i
  let p := ∑ C : Finset ι, priority N m u C
  apply bounded_schedule hm N p
  · exact fun i => Finset.single_le_sum (f := u) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  exact fun C _ => Finset.single_le_sum (f := priority N m u)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ C)

end Threshold

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
