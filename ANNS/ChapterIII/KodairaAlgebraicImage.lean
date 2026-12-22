module

public import ANNS.ChapterIII.ChowAtlasEmbedding
public import ANNS.ChapterIII.KodairaEmbeddingTheorem

/-! # ANNS v1.2, p. 512. Chow's theorem applied to the Kodaira embedding

The homogeneous equations and the reduced structure belong to the target of
the complete linear system in the given basis.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6000
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 210000

open CategoryTheory TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding

open ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open HolBundle HolBundle.Presentation ProjectiveAtlas ProjectiveMetric
open scoped Topology Classical

variable {X : Type} [TopologicalSpace X] [CompactSpace X]
  {A : Atlas X} {L : HolBundle.Object A 1} {n : ℕ}

theorem Realizes.algebraic {σ : H (n+1) →ₗ[ℂ] Global L} {F : X → Space n}
    (h : Realizes σ F) : Chow.AlgebraicEmbedding A F := by
  have e : A.Embedding (standard n) F := h.embedding
  exact Chow.of_proper_embedding ⟨e, e.embedding.continuous.isProperMap⟩

theorem VeryAmple.algebraic_system (h : VeryAmple L)
    (b : H (n+1) ≃ₗ[ℂ] Global L) :
    ∃ F : X → Space n, Realizes b.toLinearMap F ∧ Chow.AlgebraicEmbedding A F := by
  obtain ⟨F,e⟩ := h.2 b
  exact ⟨F,e,e.algebraic⟩

/-- The case of an empty source needs no nonzero sections. -/
theorem VeryAmple.algebraic (h : VeryAmple L) : Chow.Algebraic A.object := by
  have aux : ∀ k, (H k ≃ₗ[ℂ] Global L) → Chow.Algebraic A.object := by
    intro k b
    cases k with
    | zero =>
      obtain ⟨G,_⟩ := h.2 b
      let : IsEmpty X := ⟨fun x ↦ no_projective_zero (G x)⟩
      let F : X → Space 0 := isEmptyElim
      have e := (continuous_of_discreteTopology (f := F)).isClosedEmbedding
        (fun {x} => isEmptyElim x)
      have u : A.ProperEmbedding (standard 0) F :=
        ⟨⟨fun x ↦ isEmptyElim x, e.isEmbedding⟩, e.isProperMap⟩
      exact (Chow.of_proper_embedding u).algebraic
    | succ n =>
      obtain ⟨_,_,t⟩ := h.algebraic_system b
      exact t.algebraic
  obtain ⟨b,_⟩ := h.exists_basis
  exact aux _ b

variable [T2Space X] (L)

/-- III.2.136 followed by III.2.172, for every sufficiently high power
and every basis. The map still realizes the complete linear system. -/
theorem algebraic_systems (p : ∃ h : L.data.Metric, h.IsPositive) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, VeryAmple (Line.power L m) ∧
      ∀ {k : ℕ} (b : H (k+1) ≃ₗ[ℂ] Global (Line.power L m)),
        ∃ F : X → Space k, Realizes b.toLinearMap F ∧ Chow.AlgebraicEmbedding A F := by
  obtain ⟨m₀,h⟩ := (theorem_2_136 L).mp p
  exact ⟨m₀,fun m hm ↦ ⟨h m hm, fun b ↦ (h m hm).algebraic_system b⟩⟩

theorem algebraic_of_positive (p : ∃ h : L.data.Metric, h.IsPositive) :
    Chow.Algebraic A.object := by
  obtain ⟨m₀,h⟩ := (theorem_2_136 L).mp p
  exact (h _ le_rfl).algebraic

end ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding
