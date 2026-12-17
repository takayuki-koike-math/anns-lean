module

public import ANNS.ChapterIII.LiftImmersion

/-! # ANNS III.2.9. Neighborhoods on which an immersion is an embedding -/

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

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace Atlas

variable {A : Atlas X} {B : Atlas Y} {C : Atlas Z} {F : X → Y} {G : Y → Z}
    {x : X} {f g : X → ℂ}

open Function Topology

variable {a : Chart X} {b : Chart Y}

theorem ImmersionAt.local_embedding (hf : A.ImmersionAt B F x) :
    ∃ U : Opens X, x ∈ U ∧ (A.openAtlas U).Embedding B (F ∘ Subtype.val) := by
  obtain ⟨G,hg,he⟩ := hf.retraction
  obtain ⟨V,hv,ho,hx⟩ := mem_nhds_iff.mp hg.eventually
  obtain ⟨U,hu,hU,ht⟩ := mem_nhds_iff.mp
    ((hf.eventually.and he).and (hf.1.1.eventually (ho.eventually_mem hx)))
  let W : Opens X := ⟨U,hU⟩
  refine ⟨W,ht,fun y ↦ (hu y.property).1.1.comp ((A.open_embedding W).immersion y),?_⟩
  let f : W → V := fun y ↦ ⟨F y.val,(hu y.property).2⟩
  let g : V → X := G ∘ Subtype.val
  have hfc : Continuous f := by
    apply Continuous.subtype_mk
    exact continuous_iff_continuousAt.mpr fun y ↦
      (hu y.property).1.1.1.1.comp continuousAt_subtypeVal
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun y ↦
    (hv y.property).1.comp continuousAt_subtypeVal
  have hgf : g ∘ f = Subtype.val := funext fun y ↦ (hu y.property).1.2
  have hgf' : IsEmbedding (g ∘ f) := hgf.symm ▸ IsEmbedding.subtypeVal
  exact IsEmbedding.subtypeVal.comp (IsEmbedding.of_comp hfc hgc hgf')

theorem Immersion.local_embedding (hf : A.Immersion B F) (x : X) :
    ∃ U : Opens X, x ∈ U ∧ (A.openAtlas U).Embedding B (F ∘ Subtype.val) :=
  (hf x).local_embedding

theorem Embedding.comp (hg : B.Embedding C G) (hf : A.Embedding B F) :
    A.Embedding C (G ∘ F) :=
  ⟨hg.immersion.comp hf.immersion,hg.embedding.comp hf.embedding⟩

theorem ProperEmbedding.comp (hg : B.ProperEmbedding C G) (hf : A.ProperEmbedding B F) :
    A.ProperEmbedding C (G ∘ F) :=
  ⟨hg.toEmbedding.comp hf.toEmbedding,hg.proper.comp hf.proper⟩

end Atlas

end ANNS.ChapterIII.ComplexGeometry
