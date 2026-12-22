module

public import ANNS.ChapterIII.MarkedThresholdFace

/-! # ANNS III.2.71–72. Selecting a centre with small exceptional exponent -/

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

/-- For a fixed bound on the exponents, erasing any one index strictly
increases this integer while the subset remains eligible. -/
def priority (N m : ℕ) (u : ι → ℕ) (C : Finset ι) : ℕ :=
  (m - C.card) * (N+1) + ∑ i ∈ C, u i

def Bounded (E : Faces ι) (u : ι → ℕ) (m N p : ℕ) : Prop :=
  ∀ C, Eligible E u m C → priority N m u C ≤ p

theorem Eligible.priority_pos (h : Eligible E u m C) (hm : 0 < m) :
    0 < priority N m u C :=
  (hm.trans_le h.weight).trans_le (Nat.le_add_left _ _)

theorem Eligible.erase (h : Eligible E u m C) (i : ι)
    (v : m ≤ ∑ j ∈ C.erase i, u j) : Eligible E u m (C.erase i) := by
  obtain ⟨s,hs,hC⟩ := h.occurs
  exact ⟨⟨s,hs,fun _ e => hC (Finset.erase_subset _ _ e)⟩,
    (Finset.card_le_card (Finset.erase_subset _ _)).trans h.small,v⟩

theorem Eligible.priority_erase (h : Eligible E u m C) (w : u i ≤ N) (hi : i ∈ C) :
    priority N m u C < priority N m u (C.erase i) := by
  have v := h.small
  have t := Finset.card_pos.mpr (show C.Nonempty from ⟨i,hi⟩)
  have a : m - (C.erase i).card = m - C.card + 1 := by
    rw [Finset.card_erase_of_mem hi]
    omega
  have k := Finset.sum_erase_add _ u hi
  rw [priority,priority,a,Nat.succ_mul]
  omega

theorem Bounded.exceptional (b : Bounded E u m N p) (v : ∀ i, u i ≤ N)
    (c : Eligible E u m C) (h : p ≤ priority N m u C) (hi : i ∈ C) :
    divideAt C u m none < u i := by
  have e : (∑ j ∈ C.erase i, u j) < m := by
    by_contra! t
    exact (c.priority_erase (v i) hi).not_ge ((b _ (c.erase i t)).trans h)
  have w := c.weight
  have r := Finset.sum_erase_add _ u hi
  rw [divideAt]
  omega

theorem Bounded.weights (b : Bounded E u m N p) (v : ∀ i, u i ≤ N)
    (hm : 0 < m) (c : Eligible E u m C) (h : p ≤ priority N m u C) :
    ∀ i, divideAt C u m i ≤ N := by
  rintro (_|i)
  · obtain ⟨i,hi⟩ := c.nonempty hm
    exact (b.exceptional v c h hi).le.trans (v i)
  exact v i

end Threshold

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
