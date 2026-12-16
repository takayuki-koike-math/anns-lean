module

public import ANNS.ChapterII.CechLimitComplete

/-! # ANNS II.3.118. A bounded set lifts to a bounded set in a single original stage. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.Comparison.FrechetCech.StrictPresentation

open Topology Filter Function Set
open scoped Pointwise
universe u
variable {E : Type u} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [PolynormableSpace ℂ E] (P : StrictPresentation E)
attribute [local instance] groups modules structures
attribute [local instance] reals scalarTower real_smul convex stage_group


@[instance_reducible]
def uniform (E : Type u) [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [PolynormableSpace ℂ E] : UniformSpace E :=
  letI := (PolynormableSpace.withSeminorms ℂ E).isTopologicalAddGroup
  IsTopologicalAddGroup.rightUniformSpace E

theorem uniform_group :
    letI := uniform E
    IsUniformAddGroup E := by
  have := (PolynormableSpace.withSeminorms ℂ E).isTopologicalAddGroup
  exact isUniformAddGroup_of_addCommGroup

include P in
theorem complete_uniform :
    letI := uniform E
    CompleteSpace E := by
  let := uniform E
  have := uniform_group (E := E)
  exact P.complete

include P in
theorem separated : T2Space E := by
  let := uniform E
  have := uniform_group (E := E)
  exact P.hausdorff

theorem closed_embedding (i : ℕ) : IsClosedEmbedding (P.embed i) := by
  let := uniform E
  have := uniform_group (E := E)
  have := P.hausdorff
  have := (P.frechet i).complete
  exact (P.embedding i).isClosedEmbedding

theorem bounded_subset_stage {B : Set E} (h : Bornology.IsVonNBounded ℂ B) :
    ∃ i, B ⊆ range (P.embed i) := by
  let := Module.restrictScalars ℝ ℂ E
  have := IsScalarTower.restrictScalars ℝ ℂ E
  have : ContinuousSMul ℝ E :=
    ⟨(Complex.continuous_ofReal.comp continuous_fst).smul continuous_snd⟩
  have : LocallyConvexSpace ℝ E := (PolynormableSpace.withSeminorms ℂ E).toLocallyConvexSpace
  have := (PolynormableSpace.withSeminorms ℂ E).isTopologicalAddGroup
  have := P.separated
  exact StrictLF.bounded_subset_stage P.images P.monotone P.cover
    (fun i ↦ (P.closed_embedding i).isClosed_range) P.isFinal (h.restrict_scalars ℝ)

theorem bounded_iff (B : Set E) :
    Bornology.IsVonNBounded ℂ B ↔
      ∃ i, B ⊆ range (P.embed i) ∧ Bornology.IsVonNBounded ℂ (P.embed i ⁻¹' B) := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := P.bounded_subset_stage h
    have := (P.frechet i).seminorms
    exact ⟨i,hi,(P.closed_embedding i).isEmbedding.isInducing.isVonNBounded
      (f := P.embed i) (h.subset (image_preimage_subset _ _))⟩
  · rintro ⟨i,hi,h⟩
    have := (P.frechet i).seminorms
    let f : P.stage i →L[ℂ] E := ⟨P.embed i,P.continuous i⟩
    rw [← image_preimage_eq_of_subset hi]
    exact h.image f

end ANNS.ChapterII.OrderedCech.Comparison.FrechetCech.StrictPresentation
