module

public import ANNS.ChapterIII.ChowReducedImage
public import ANNS.ChapterIII.EmbeddedImage
public import ANNS.ChapterIII.VanishingSubspace
public import ANNS.ChapterIII.AtlasIsomorphisms
public import ANNS.ChapterIII.AdjunctionImmersion
public import ANNS.ChapterIII.ReductionRegularSet

/-! # ANNS v1.2, pp. 511–512. Chow's theorem for embeddings of manifolds

The holomorphic maps defined using atlases and using locally ringed spaces
give the same embedded reduced complex space. The ambient dimension and
the given holomorphic map are retained.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry.Chow

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Set
open AnalyticGeometry ProjectiveAtlas ProjectiveMetric
open scoped Topology Classical

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {A : Atlas X} {B : Atlas Y} {F : X → Y} {n : ℕ}

theorem from_atlas (u : A.ProperEmbedding B F) :
    ProperEmbedding (Atlas.morphism u.immersion.regular) := by
  have h := precompose u.biholo.toIso
    ((presentation_iff u.image.inclusionMap).mpr u.image.presentation)
  have e : u.biholo.toIso.hom ≫ u.image.inclusionMap = Atlas.morphism u.immersion.regular :=
    Atlas.unique _ (fun _ ↦ rfl)
  exact e ▸ h

theorem atlas_iff (f : A.object ⟶ B.object) :
    ProperEmbedding f ↔ A.ProperEmbedding B (Functions.base f) := by
  refine ⟨fun u ↦ ⟨⟨?_,u.embedding⟩,u.proper⟩, fun u ↦ ?_⟩
  · exact Adjunction.immersion_of_stalks (X := TopCat.of Y) (Y := TopCat.of X)
      (A := B) (B := A) f u.surjective
  · have e : f = Atlas.morphism u.immersion.regular := Atlas.unique _ (fun _ ↦ rfl)
    exact e.symm ▸ from_atlas u

variable {G : X → Space n}

/-- The equations describe the prescribed embedding as a map of ℂ-spaces. -/
def AlgebraicEmbedding (A : Atlas X) (G : X → Space n) : Prop :=
  ∃ (h : A.ProperEmbedding (standard n) G) (k : ℕ) (P : Fin k → Form n),
    (∀ i, ∃ d, (P i).IsHomogeneous d) ∧ range G = zeros P ∧
    ∃ e : A.object ≅ (vanishing (target n) (zeros P)).object,
      e.hom ≫ (vanishing (target n) (zeros P)).inclusionMap =
        Atlas.morphism h.immersion.regular

theorem of_proper_embedding (u : A.ProperEmbedding (standard n) G) :
    AlgebraicEmbedding A G := by
  let : SecondCountableTopology (Space n) := (standard_manifold n).1.countable
  let : SecondCountableTopology X := u.embedding.secondCountableTopology
  let : T2Space (Space n) := (standard_manifold n).1.hausdorff
  let : T2Space X := u.embedding.t2Space
  have h := A.manifold
  obtain ⟨k,P,d,e,_,_,_,i,r⟩ := algebraic_image (n := n) (example_2_31_i h)
    (Components.manifold_reduced h) _ (from_atlas u)
  exact ⟨u,k,P,d,e,i,r⟩

theorem AlgebraicEmbedding.algebraic (h : AlgebraicEmbedding A G) : Algebraic A.object := by
  obtain ⟨_,k,P,d,_,i,_⟩ := h
  exact ⟨n,k,P,d,⟨i⟩⟩

end ANNS.ChapterIII.ComplexGeometry.Chow
