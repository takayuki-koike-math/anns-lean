module

public import ANNS.ChapterI.ManifoldPullbackComposition
public import ANNS.ChapterI.ManifoldDeRhamComplex

/-! # Contravariant maps on the actual manifold de Rham quotients

The maps descend from tangent pullback. Their identity and composition laws,
and the isomorphism induced by a diffeomorphism, are proved in every degree.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Bundle
open scoped ContDiff Manifold

namespace ANNS.ManifoldDeRham

variable {E M V N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace N] [ChartedSpace V N] [IsManifold 𝓘(ℝ,V) ∞ N]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    (D : SmoothBundle.AdaptedCenters (E := V) (Fin 1 → ℂ) (Trivial N (Fin 1 → ℂ)))
    (τ : N → M) (hτ : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ τ)

def pullbackCycles (p : ℕ) : cycles A p →ₗ[ℂ] cycles D p where
  toFun η := ⟨ManifoldFormMaps.smoothPullback A D τ hτ η.val,by
    change ManifoldExteriorDerivative.smoothD D _=0
    rw [ManifoldFormMaps.smoothPullback_d,
      show ManifoldExteriorDerivative.smoothD A η.val=0 from η.property]
    exact (ManifoldFormMaps.smoothPullbackLM A D τ hτ).map_zero⟩
  map_add' η ζ := Subtype.ext ((ManifoldFormMaps.smoothPullbackLM A D τ hτ).map_add _ _)
  map_smul' z η := Subtype.ext ((ManifoldFormMaps.smoothPullbackLM A D τ hτ).map_smul _ _)

theorem pullback_boundaries (p : ℕ) :
    boundaries A p ≤ (boundaries D p).comap (pullbackCycles A D τ hτ p) := by
  cases p with
  | zero => exact bot_le
  | succ p =>
    rintro _ ⟨η,rfl⟩
    refine ⟨ManifoldFormMaps.smoothPullback A D τ hτ η,?_⟩
    apply Subtype.ext
    exact ManifoldFormMaps.smoothPullback_d A D τ hτ η

def pullback (p : ℕ) : Cohomology A p →ₗ[ℂ] Cohomology D p :=
  (boundaries A p).mapQ (boundaries D p) (pullbackCycles A D τ hτ p)
    (pullback_boundaries A D τ hτ p)

theorem pullback_classOf (p : ℕ) (η : cycles A p) :
    pullback A D τ hτ p (classOf A p η)=classOf D p (pullbackCycles A D τ hτ p η) := rfl

omit D τ hτ in
theorem pullback_id (p : ℕ) (z : Cohomology A p) : pullback A A id contMDiff_id p z=z := by
  obtain ⟨η,rfl⟩ := classOf_surjective A p z
  rw [pullback_classOf]
  congr 1
  apply Subtype.ext
  exact ManifoldFormMaps.smoothPullback_id A η.val

variable {W P : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [TopologicalSpace P] [ChartedSpace W P] [IsManifold 𝓘(ℝ,W) ∞ P]
    (B : SmoothBundle.AdaptedCenters (E := W) (Fin 1 → ℂ) (Trivial P (Fin 1 → ℂ)))
    (σ : P → N) (hσ : ContMDiff 𝓘(ℝ,W) 𝓘(ℝ,V) ∞ σ)

theorem pullback_comp (p : ℕ) (z : Cohomology A p) :
    pullback A B (τ ∘ σ) (hτ.comp hσ) p z=
      pullback D B σ hσ p (pullback A D τ hτ p z) := by
  obtain ⟨η,rfl⟩ := classOf_surjective A p z
  rw [pullback_classOf,pullback_classOf,pullback_classOf]
  congr 1
  apply Subtype.ext
  exact ManifoldFormMaps.smoothPullback_comp A D B τ hτ σ hσ η.val

omit B σ hσ in
theorem pullback_inverse (σ : M → N) (hσ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ σ)
    (hi : τ ∘ σ=id) (p : ℕ) (z : Cohomology A p) :
    pullback D A σ hσ p (pullback A D τ hτ p z)=z := by
  obtain ⟨η,rfl⟩ := classOf_surjective A p z
  rw [pullback_classOf,pullback_classOf]
  congr 1
  apply Subtype.ext
  exact ManifoldFormMaps.smoothPullback_inverse A D τ hτ σ hσ hi η.val

omit τ hτ B σ hσ in
def diffeomorphismEquiv (e : N ≃ₜ M)
    (he : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ (e : N → M))
    (hi : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ (e.symm : M → N)) (p : ℕ) :
    Cohomology A p ≃ₗ[ℂ] Cohomology D p :=
  { pullback A D e he p with
    invFun := pullback D A e.symm hi p
    left_inv := pullback_inverse A D e he e.symm hi (funext e.apply_symm_apply) p
    right_inv := pullback_inverse D A e.symm hi e he (funext e.symm_apply_apply) p }

end ANNS.ManifoldDeRham
