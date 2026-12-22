module

public import ANNS.ChapterIII.SamuelCostBasic

/-! # ANNS III.2.71–72. Cumulative count and cost of a full pivot frame -/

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

abbrev slot (j : Positions N k) := j.val.val

theorem slot_below [Fintype ι] (N : Set (Multiset ι)) (h : d ≤ k) :
    below (fun j : Positions N k => (slot j).card) d = counts N d := by
  refine Fintype.card_congr ?_
  exact {
    toFun := fun p => ⟨⟨slot p.val,p.property⟩,p.val.property⟩
    invFun := fun p => ⟨⟨⟨slot p,p.val.property.trans h⟩,p.property⟩,p.val.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

theorem required_pivots [Fintype ι] (N : Set (Multiset ι)) (k : ℕ) :
    required (counts N) k (Fintype.card (Positions N k)) =
      ∑ j : Positions N k, (slot j).card :=
  required_eq (fun j => (slot j).card) (fun _ => slot_below N)
    fun j => j.val.property.trans (Nat.le_succ k)

theorem counts_le [Fintype ι] (N : Set (Multiset ι)) (h : d ≤ k) :
    counts N d ≤ Fintype.card (Positions N k) := by
  rw [← slot_below N h]
  exact Fintype.card_subtype_le _

theorem required_plus [Fintype ι] (N : Set (Multiset ι)) (k : ℕ) :
    required (counts N) k (Fintype.card (Positions N k)+1) =
      (∑ j : Positions N k, (slot j).card) + (k+1) := by
  rw [required_add _ _ (fun _ => counts_le N),required_pivots,mul_one]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
