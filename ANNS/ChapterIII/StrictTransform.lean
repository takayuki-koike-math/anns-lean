module

public import ANNS.ChapterIII.FiniteExceptionalSets
public import ANNS.ChapterIII.ExclusiveComponents

/-! # ANNS III.2.70. Set-theoretic strict transform, image and exceptional support. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Modification

open LocRingSpC

attribute [local instance] OpenLift.incl_open

variable {S L : LocRingSpC} {φ : T ⟶ R} {ψ : S ⟶ T}

open Components Dimension


/-- The centre A and the set E to be transformed have different roles. -/
def strict (φ : T ⟶ R) (A E : Set R.space) := closure (φ.val.base ⁻¹' (E \ A))

theorem strict_closed (φ : T ⟶ R) (A E : Set R.space) : IsClosed (strict φ A E) :=
  isClosed_closure

theorem strict_subset (φ : T ⟶ R) (A : Set R.space) (he : IsClosed B) :
    strict φ A B ⊆ φ.val.base ⁻¹' B :=
  closure_minimal (preimage_mono sdiff_subset) (he.preimage φ.val.base.hom.continuous)

theorem strict_off (φ : T ⟶ R) (he : IsClosed B) {p : T.space} (hp : φ.val.base p ∉ A) :
    p ∈ strict φ A B ↔ φ.val.base p ∈ B :=
  ⟨fun h ↦ strict_subset φ A he h,fun h ↦ subset_closure ⟨h,hp⟩⟩

theorem total_set (φ : T ⟶ R) (he : IsClosed B) (ha : A ⊆ B) :
    φ.val.base ⁻¹' B = strict φ A B ∪ (φ.val.base ⁻¹' A) := by
  apply Set.Subset.antisymm _ (union_subset (strict_subset φ A he) (preimage_mono ha))
  intro p hp
  by_cases hx : φ.val.base p ∈ A
  · exact Or.inr hx
  exact Or.inl ((strict_off φ he hx).mpr hp)

theorem Over.strict_image (h : Over φ A) (hb : AnalyticSubset R B)
    (hi : Components.Irreducible R B) (hn : ¬ B ⊆ A) :
    φ.val.base '' strict φ A B = B := by
  refine Set.Subset.antisymm (image_subset_iff.mpr (strict_subset _ _ (analytic_closed hb))) ?_
  have e : B \ A ⊆ φ.val.base '' strict φ A B := by
    intro p hp
    obtain ⟨z,rfl⟩ := h.onto p
    exact ⟨z,subset_closure hp,rfl⟩
  exact (hi.dense h.target hb h.analytic hn).ge.trans
    (closure_minimal e (h.proper.isClosedMap _ (strict_closed _ _ _)))

end Modification

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
