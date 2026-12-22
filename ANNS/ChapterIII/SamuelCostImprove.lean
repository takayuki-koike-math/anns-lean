module

public import ANNS.ChapterIII.SamuelCostFull

/-! # ANNS III.2.71–72. A deficit of ranks forces positive weight on a unit minor -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2280000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel

open Set IsLocalRing
open scoped Classical nonZeroDivisors
open SurfaceDescent.Curve
variable {A B : Type} [CommRing A] [CommRing B] {D P Q I : Ideal A}
    {a x y : A} {ι σ : Type} {m n k d r : ℕ}
variable {α : ℂ →+* A} {β : ℂ →+* B} {f : A →+* B}
variable {s t u v : Multiset ι} {i j : ι}
variable {H H₁ : ℕ → ℕ} {N : Set (Multiset ι)} {ν : σ → ℕ}

theorem required_agree (h : ∀ i, i ≤ k → H₁ i = H i) (b : ℕ) :
    required H₁ k b = required H k b :=
  Finset.sum_congr rfl fun _ hi => by rw [h _ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]

theorem required_grow (H : ℕ → ℕ) (h : d ≤ k) (b : ℕ) :
    required H d b ≤ required H k b :=
  Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ h))

theorem required_improve [Fintype ι] (h : d ≤ k)
    (l : ∀ i, i < d → H i = counts N i) (r : H d < counts N d) :
    (∑ j : Positions N d, (slot j).card) <
      required H k (Fintype.card (Positions N d)) := by
  refine lt_of_lt_of_le ?_ (required_grow H h _)
  rw [← required_pivots,required,required,Finset.sum_range_succ,Finset.sum_range_succ]
  have e : ∑ i ∈ Finset.range d, (Fintype.card (Positions N d) - counts N i) =
      ∑ i ∈ Finset.range d, (Fintype.card (Positions N d) - H i) :=
    Finset.sum_congr rfl fun _ hi => by rw [l _ (Finset.mem_range.mp hi)]
  rw [e]
  gcongr

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
