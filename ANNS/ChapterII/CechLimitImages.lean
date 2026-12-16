module

public import ANNS.ChapterII.CechLimitTransport

/-! # ANNS II.3.118. Strict presentation by the actual images of arbitrary finite-dimensional Hausdorff stages. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 80000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.Comparison.FrechetCech.Sequence

open Topology Set
universe u
variable {X : TopCat.{u}} {Z : Set X} {F : AbSheaf X} [SectionSpaces F]
    (P : ℕ → Along.Stage Z F) (h : ∀ m, Along.Smaller (P (m+1)) (P m)) (n : ℕ)

variable (hf : ∀ m, FrechetIntersections F (P m).family)
    (ht : ∀ m, T2Space (term P n m)) (hd : ∀ m, FiniteDimensional ℂ (term P n m))

include hf ht hd in
theorem finest {B : Type*} [AddCommGroup B] [Module ℂ B] [TopologicalSpace B]
    [PolynormableSpace ℂ B] (f : Limit P h n →ₗ[ℂ] B) : Continuous f := by
  apply (final_topology P h n f).mpr
  intro i
  have := (P i).finite
  have := (quotient_locally_convex F _ (hf i) n).1
  have := (PolynormableSpace.withSeminorms ℂ B).isTopologicalAddGroup
  exact LinearMap.continuous_of_finiteDimensional _

def by_images (hf : ∀ m, FrechetIntersections F (P m).family)
    (ht : ∀ m, T2Space (term P n m)) (hd : ∀ m, FiniteDimensional ℂ (term P n m)) :
    StrictPresentation (Limit P h n) :=
  StrictPresentation.of_legs (term P n) (leg P h n) (step P h n)
    (leg_step P h n) (exists_rep P h n) hd
    (fun f ↦ finest P h n hf ht hd f)

variable [Trace.PointSeparated Z] (hZ : IsCompact Z) (hc : Along.CoverCofinal P)

def image_presentation (hf : ∀ m, FrechetIntersections F (P m).family)
    (ht : ∀ m, T2Space (term P n m)) (hd : ∀ m, FiniteDimensional ℂ (term P n m)) :
    StrictPresentation (Center P h n hZ hc) :=
  (by_images P h n hf ht hd).transport (centerHomeo P h n hZ hc)

include hf ht hd in
theorem center_finest {B : Type*} [AddCommGroup B] [Module ℂ B] [TopologicalSpace B]
    [PolynormableSpace ℂ B] (f : Center P h n hZ hc →ₗ[ℂ] B) : Continuous f := by
  apply (center_final P h n hZ hc f).mpr
  intro i
  have := (P i).finite
  have := (quotient_locally_convex F _ (hf i) n).1
  have := (PolynormableSpace.withSeminorms ℂ B).isTopologicalAddGroup
  exact LinearMap.continuous_of_finiteDimensional _

end ANNS.ChapterII.OrderedCech.Comparison.FrechetCech.Sequence
