module

public import ANNS.ChapterIII.EmbeddingEquations
public import ANNS.ChapterIII.SubmanifoldMaps

/-! # ANNS III.2.9. Properness and the inverse on a closed image -/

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

theorem ImmersionAt.lift {g : Z → X} {z : Z} (hf : A.ImmersionAt B F (g z))
    (hc : ContinuousAt g z) (hg : C.RegularAt B (F ∘ g) z) : C.RegularAt A g z := by
  obtain ⟨K,hk,he⟩ := hf.retraction
  exact (hk.comp (F := F ∘ g) hg).congr (hc.eventually he)

theorem Embedding.cancel {g : Z → X} {z : Z} (hf : A.Embedding B F) :
    C.RegularAt B (F ∘ g) z ↔ C.RegularAt A g z :=
  ⟨fun h ↦ (hf.immersion _).lift (hf.embedding.continuousAt_iff.mpr h.1) h,
    fun h ↦ (hf.immersion _).1.comp h⟩

theorem Embedding.proper_iff (hf : A.Embedding B F) :
    A.ProperEmbedding B F ↔ IsClosed (range F) :=
  ⟨fun h ↦ h.proper.isClosedMap.isClosed_range,
    fun hc ↦ ⟨hf,(show IsClosedEmbedding F from ⟨hf.embedding,hc⟩).isProperMap⟩⟩

def ProperEmbedding.biholo (hf : A.ProperEmbedding B F) :
    A.Biholo hf.image.atlas where
  e := hf.embedding.toHomeomorph.toEquiv
  hol := (hf.image.regular_iff _).mpr hf.immersion.regular
  inv := by
    intro y
    apply hf.toEmbedding.cancel.mp
    apply (hf.image.inclusion y).congr
    exact Eventually.of_forall fun z ↦
      congrArg Subtype.val (hf.embedding.toHomeomorph.apply_symm_apply z).symm

theorem ProperEmbedding.dim (hf : A.ProperEmbedding B F) (x : X) :
    B.dim (F x) = A.dim x + hf.image.codim (hf.biholo.e x) := by
  rw [hf.biholo.dim_eq x]
  exact hf.image.dimension (hf.biholo.e x)

end Atlas

end ANNS.ChapterIII.ComplexGeometry
