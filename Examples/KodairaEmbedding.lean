import ANNS.ChapterIII.KodairaEmbedding

noncomputable section

open ANNS.ChapterIII ComplexGeometry KodairaEmbedding
open scoped LinearAlgebra.Projectivization

variable {X : Type} [TopologicalSpace X] {A : Atlas X} [T2Space X] [CompactSpace X]
    (L : HolBundle.Object A 1)

example (h : L.data.Metric) (hp : h.IsPositive) :
    ∃ k : ℕ,∀ m ≥ k,∀ {r : ℕ}
      (b : (Fin r → ℂ) ≃ₗ[ℂ] Global (HolBundle.Line.power L m)),
      ∃ F : X → ℙ ℂ (Fin r → ℂ),Realizes b.toLinearMap F := by
  obtain ⟨k,hk⟩ := (theorem_2_136 L).mp ⟨h,hp⟩
  exact ⟨k,fun m hm => (hk m hm).2⟩

example {k m : ℕ} (hm : 0 < m)
    {σ : (Fin k → ℂ) →ₗ[ℂ] Global (HolBundle.Line.power L m)} {F : X → ℙ ℂ (Fin k → ℂ)}
    (hF : BySections σ F) (hi : A.Embedding (projective k) F) :
    ∃ h : L.data.Metric,h.IsPositive :=
  kodaira_converse L hm hF hi.immersion

example {r : ℕ} [FiniteDimensional ℂ (Global L)]
    (b : (Fin r → ℂ) ≃ₗ[ℂ] Global L) {F : X → ℙ ℂ (Fin r → ℂ)}
    (hF : Realizes b.toLinearMap F) (x : X) :
    (inBasis b (F x)).carrier = LinearMap.ker (ev L x) :=
  evaluation_kernel b hF.sections x
