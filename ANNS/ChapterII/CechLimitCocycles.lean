module

public import ANNS.ChapterII.CechLimitRepresentatives

/-! # ANNS II.3.118. Represent a bounded set in the central cohomology by one bounded set of actual cocycles. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.Comparison.FrechetCech.Sequence

open Topology Set
universe u
variable {X : TopCat.{u}} {Z : Set X} {F : AbSheaf X} [SectionSpaces F]
    (P : ℕ → Along.Stage Z F) (h : ∀ m, Along.Smaller (P (m+1)) (P m)) (n : ℕ)

variable (hf : ∀ m, FrechetIntersections F (P m).family)
    (ht : ∀ m, T2Space (term P n m)) (hd : ∀ m, FiniteDimensional ℂ (term P n m))
include hf ht hd
variable [Trace.PointSeparated Z] (hZ : IsCompact Z) (hc : Along.CoverCofinal P)


theorem bounded_cocycles (A : Set (Center P h n hZ hc)) :
    Bornology.IsVonNBounded ℂ A ↔
    ∃ (i : ℕ) (B : Set (Zc F (P i).family n)), Bornology.IsVonNBounded ℂ B ∧
      (centerIn P h n hZ hc i ∘ (Bc F (P i).family n).mkQ) '' B = A := by
  rw [bounded_center P h n hf ht hd hZ hc]
  constructor
  · rintro ⟨i,B,hb,rfl⟩
    have := (P i).finite
    have := (quotient_locally_convex F _ (hf i) n).1
    have := (cycle_spaces F _ (hf i) n).seminorms
    obtain ⟨V,hv,he⟩ := StrictPresentation.lift_bounded_onto (Bc F (P i).family n).mkQ
      (Bc F (P i).family n).mkQ_surjective hb
    exact ⟨i,V,hv,by rw [Set.image_comp,he]⟩
  · rintro ⟨i,B,hb,rfl⟩
    have := (P i).finite
    have := (quotient_locally_convex F _ (hf i) n).1
    have := (cycle_spaces F _ (hf i) n).seminorms
    exact ⟨i,_,hb.image (Bc F (P i).family n).mkQL,(Set.image_comp _ _ _).symm⟩

end ANNS.ChapterII.OrderedCech.Comparison.FrechetCech.Sequence
