module

public import ANNS.ChapterII.CechLimitLegs

/-! # ANNS II.3.118. A bounded set in an image has a bounded lift to the original finite-dimensional stage. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.Comparison.FrechetCech.StrictPresentation

open Topology Set


variable {A B : Type*} [AddCommGroup A] [Module ℂ A] [TopologicalSpace A]
    [PolynormableSpace ℂ A] [AddCommGroup B] [Module ℂ B] [TopologicalSpace B]
    [PolynormableSpace ℂ B] [T2Space B]
    (f : A →ₗ[ℂ] B)

theorem lift_bounded_range [FiniteDimensional ℂ f.range] {U : Set B}
    (h : Bornology.IsVonNBounded ℂ U) (hs : U ⊆ range f) :
    ∃ V : Set A, Bornology.IsVonNBounded ℂ V ∧ f '' V = U := by
  obtain ⟨s,he⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  have hs' (z : f.range) : f (s z) = z.val :=
    congrArg Subtype.val (LinearMap.congr_fun he z)
  have := (PolynormableSpace.withSeminorms ℂ A).isTopologicalAddGroup
  have := (PolynormableSpace.withSeminorms ℂ B).isTopologicalAddGroup
  let g : f.range →L[ℂ] A := ⟨s,s.continuous_of_finiteDimensional⟩
  have hV : Bornology.IsVonNBounded ℂ (f.range.subtype ⁻¹' U) :=
    Topology.IsInducing.subtypeVal.isVonNBounded (f := f.range.subtype)
      (h.subset (image_preimage_subset _ _))
  refine ⟨_,hV.image g,?_⟩
  rw [image_image,show (fun x ↦ f (g x)) = f.range.subtype from funext hs']
  exact image_preimage_eq_of_subset fun x hx ↦ ⟨⟨x,hs hx⟩,rfl⟩

theorem lift_bounded [FiniteDimensional ℂ A] {U : Set B}
    (h : Bornology.IsVonNBounded ℂ U) (hs : U ⊆ range f) :
    ∃ V : Set A, Bornology.IsVonNBounded ℂ V ∧ f '' V = U :=
  lift_bounded_range f h hs

theorem lift_bounded_onto [FiniteDimensional ℂ B] (hf : Function.Surjective f) {U : Set B}
    (h : Bornology.IsVonNBounded ℂ U) :
    ∃ V : Set A, Bornology.IsVonNBounded ℂ V ∧ f '' V = U :=
  lift_bounded_range f h (fun x _ ↦ hf x)

end ANNS.ChapterII.OrderedCech.Comparison.FrechetCech.StrictPresentation
