import ANNS.ChapterIII.Immersions

noncomputable section

open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry
open scoped Manifold ContDiff Topology Classical

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Atlas X} {B : Atlas Y} {n m : ℕ}

open Set TopologicalSpace

variable {F : X → Y}

example (h : A.Immersion B F) (x : X) :
    ∃ U : Opens X, x ∈ U ∧ (A.openAtlas U).Embedding B (F ∘ Subtype.val) :=
  h.local_embedding x

example (h : A.ProperEmbedding B F) : IsSubmanifold B (range F) := h.image

example (h : A.ProperEmbedding B F) :
    A.object ≅ h.image.atlas.object := h.biholo.toIso

example {S : Set X} (h : IsSubmanifold A S) :
    h.atlas.ProperEmbedding A Subtype.val := h.proper_embedding

open LeviLeaf

variable {E L : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace L] [ChartedSpace E L]
    {ι : L → X} {M : Set X}

example (h : Integral E A M ι (m+1)) :
    h.complexAtlas.Immersion A ι := h.immersion

example (h : Integral E A M ι (m+1)) (B : Atlas L) (hB : B.Immersion A ι) :
    h.complexAtlas.Equivalent B := h.natural hB

example (h : Integral E A M ι (m+1)) :
    letI := h.pure_leaf.charted
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,H m) ∞ (id : L → L) ∧
      ContMDiff 𝓘(ℝ,H m) 𝓘(ℝ,E) ∞ (id : L → L) :=
  h.smooth_structure

example [PreconnectedSpace L] (h : Integral E A M ι 1) : Subsingleton L :=
  h.point
