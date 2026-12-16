module

public import ANNS.ChapterII.CechLimitImages
public import ANNS.ChapterII.CechLimitLift

/-! # ANNS II.3.118. Bounded families come from bounded families in a single actual Čech quotient. -/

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

theorem bounded_images (A : Set (Limit P h n)) :
    Bornology.IsVonNBounded ℂ A ↔
    ∃ (i : ℕ) (B : Set (term P n i)), Bornology.IsVonNBounded ℂ B ∧ leg P h n i '' B = A := by
  constructor
  · intro ha
    obtain ⟨i,hi⟩ := StrictPresentation.bounded_legs (term P n) (leg P h n) (step P h n)
      (fun f ↦ finest P h n hf ht hd f) A ha (leg_step P h n) (exists_rep P h n) hd
    have := (P i).finite
    have := (quotient_locally_convex F _ (hf i) n).1
    have := (by_images P h n hf ht hd).separated
    exact ⟨i,StrictPresentation.lift_bounded _ ha hi⟩
  · rintro ⟨i,B,hb,rfl⟩
    have := (P i).finite
    have := (quotient_locally_convex F _ (hf i) n).1
    exact hb.image (show term P n i →L[ℂ] Limit P h n from ⟨leg P h n i,continuous_leg P h n i⟩)

variable [Trace.PointSeparated Z] (hZ : IsCompact Z) (hc : Along.CoverCofinal P)

theorem bounded_center (A : Set (Center P h n hZ hc)) :
    Bornology.IsVonNBounded ℂ A ↔
    ∃ (i : ℕ) (B : Set (term P n i)), Bornology.IsVonNBounded ℂ B ∧
      centerIn P h n hZ hc i '' B = A := by
  constructor
  · intro ha
    let e := centerHomeo P h n hZ hc
    obtain ⟨i,B,hb,he⟩ := (bounded_images P h n hf ht hd _).mp
      (ha.image e.symm.toContinuousLinearMap)
    refine ⟨i,B,hb,?_⟩
    change (fun x ↦ e (leg P h n i x)) '' B = A
    rw [← image_image,he]
    exact e.toEquiv.image_symm_image A
  · rintro ⟨i,B,hb,rfl⟩
    have := (P i).finite
    have := (quotient_locally_convex F _ (hf i) n).1
    exact hb.image (centerIn P h n hZ hc i)

end ANNS.ChapterII.OrderedCech.Comparison.FrechetCech.Sequence
