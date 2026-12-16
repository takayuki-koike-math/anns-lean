module

public import ANNS.ChapterII.CechLimitExhaustion

/-! # ANNS II.3.118. Finite stage maps may have kernels. Use their ranges in the vector space carrying the final topology. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.Comparison.FrechetCech.StrictPresentation

open Topology Set Function
universe u
variable {E : Type u} [AddCommGroup E] [Module ℂ E]
variable [TopologicalSpace E] [PolynormableSpace ℂ E]
    (V : ℕ → Type u) [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (legs : ∀ i, V i →ₗ[ℂ] E) (step : ∀ i, V i →ₗ[ℂ] V (i+1))
    (hc : ∀ i x, legs (i+1) (step i x) = legs i x)
    (he : ∀ x, ∃ i y, legs i y = x) (hf : ∀ i, FiniteDimensional ℂ (V i))


def of_legs (hc : ∀ i x, legs (i+1) (step i x) = legs i x)
    (he : ∀ x, ∃ i y, legs i y = x) (hf : ∀ i, FiniteDimensional ℂ (V i))
    (hfin : ∀ {B : Type u} [AddCommGroup B] [Module ℂ B] [TopologicalSpace B]
      [PolynormableSpace ℂ B] (f : E →ₗ[ℂ] B), Continuous f) :
    StrictPresentation E := by
  refine of_images (fun i ↦ (legs i).range) ?_ (fun i ↦ Module.Finite.range (legs i)) he hfin
  apply monotone_nat_of_le_succ
  rintro i _ ⟨x,rfl⟩
  exact ⟨step i x,hc i x⟩

theorem bounded_legs (hfin : ∀ {B : Type u} [AddCommGroup B] [Module ℂ B] [TopologicalSpace B]
    [PolynormableSpace ℂ B] (f : E →ₗ[ℂ] B), Continuous f) (A : Set E)
    (ha : Bornology.IsVonNBounded ℂ A) (hc : ∀ i x, legs (i+1) (step i x) = legs i x)
    (he : ∀ x, ∃ i y, legs i y = x) (hf : ∀ i, FiniteDimensional ℂ (V i)) :
    ∃ i, A ⊆ range (legs i) := by
  obtain ⟨i,hi⟩ := (of_legs V legs step hc he hf hfin).bounded_subset_stage ha
  refine ⟨i,?_⟩
  intro x hx
  obtain ⟨y,hy⟩ := hi hx
  exact (show y.val = x from hy) ▸ y.property

end ANNS.ChapterII.OrderedCech.Comparison.FrechetCech.StrictPresentation
