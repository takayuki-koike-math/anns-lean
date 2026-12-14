module

public import ANNS.ChapterI.ManifoldCompactDeRham
public import ANNS.ChapterI.ManifoldCohomologyPullback
public import ANNS.ChapterI.ProperCurrentDifferential

/-! # Proper pullback on actual compact manifold de Rham cohomology

Properness proves compact support of the genuine tangent pullback.
Naturality of exterior differentiation, identities, composition, and
compatibility with forgetting compact supports are proved on the quotients.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Bundle TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.ManifoldCompactDeRham

variable {E M V N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace N] [T2Space N] [ChartedSpace V N] [IsManifold 𝓘(ℝ,V) ∞ N]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    (D : SmoothBundle.AdaptedCenters (E := V) (Fin 1 → ℂ) (Trivial N (Fin 1 → ℂ)))
    (τ : N → M) (hτ : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ τ) (hp : IsProperMap τ)
    (K : CompactExhaustion M) (L : CompactExhaustion N)

def pullbackCycles (p : ℕ) : cycles A K p →ₗ[ℂ] cycles D L p where
  toFun η := ⟨ManifoldFormMaps.testPullback A D τ hτ hp K L η.val,by
    change ManifoldExteriorDerivative.testDCLM D L _=0
    rw [ManifoldFormMaps.testPullback_d,
      show ManifoldExteriorDerivative.testDCLM A K η.val=0 from η.property,map_zero]⟩
  map_add' η ζ := Subtype.ext ((ManifoldFormMaps.testPullback A D τ hτ hp K L).map_add _ _)
  map_smul' z η := Subtype.ext ((ManifoldFormMaps.testPullback A D τ hτ hp K L).map_smul _ _)

theorem pullback_boundaries (p : ℕ) :
    boundaries A K p ≤ (boundaries D L p).comap (pullbackCycles A D τ hτ hp K L p) := by
  cases p with
  | zero => exact bot_le
  | succ p =>
    rintro _ ⟨η,rfl⟩
    refine ⟨ManifoldFormMaps.testPullback A D τ hτ hp K L η,?_⟩
    apply Subtype.ext
    exact ManifoldFormMaps.testPullback_d A D τ hτ hp K L η

def pullback (p : ℕ) : Cohomology A K p →ₗ[ℂ] Cohomology D L p :=
  (boundaries A K p).mapQ (boundaries D L p) (pullbackCycles A D τ hτ hp K L p)
    (pullback_boundaries A D τ hτ hp K L p)

theorem pullback_classOf (p : ℕ) (η : cycles A K p) :
    pullback A D τ hτ hp K L p (classOf A K p η)=
      classOf D L p (pullbackCycles A D τ hτ hp K L p η) := rfl

theorem forget_pullback (p : ℕ) (z : Cohomology A K p) :
    forget D L p (pullback A D τ hτ hp K L p z)=
      ManifoldDeRham.pullback A D τ hτ p (forget A K p z) := by
  obtain ⟨η,rfl⟩ := classOf_surjective A K p z
  rfl

omit D τ hτ hp L in
theorem pullback_id (p : ℕ) (z : Cohomology A K p) :
    pullback A A id contMDiff_id isProperMap_id K K p z=z := by
  obtain ⟨η,rfl⟩ := classOf_surjective A K p z
  rw [pullback_classOf]
  congr 1
  apply Subtype.ext
  apply Subtype.ext
  exact ManifoldFormMaps.smoothPullback_id A η.val.val

variable {W P : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [TopologicalSpace P] [T2Space P] [ChartedSpace W P] [IsManifold 𝓘(ℝ,W) ∞ P]
    (B : SmoothBundle.AdaptedCenters (E := W) (Fin 1 → ℂ) (Trivial P (Fin 1 → ℂ)))
    (σ : P → N) (hσ : ContMDiff 𝓘(ℝ,W) 𝓘(ℝ,V) ∞ σ) (hq : IsProperMap σ)
    (J : CompactExhaustion P)

theorem pullback_comp (p : ℕ) (z : Cohomology A K p) :
    pullback A B (τ ∘ σ) (hτ.comp hσ) (hp.comp hq) K J p z=
      pullback D B σ hσ hq L J p (pullback A D τ hτ hp K L p z) := by
  obtain ⟨η,rfl⟩ := classOf_surjective A K p z
  rw [pullback_classOf,pullback_classOf,pullback_classOf]
  congr 1
  apply Subtype.ext
  apply Subtype.ext
  exact ManifoldFormMaps.smoothPullback_comp A D B τ hτ σ hσ η.val.val

omit B σ hσ hq J in
theorem pullback_inverse (σ : M → N) (hσ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ σ)
    (hq : IsProperMap σ) (hi : τ ∘ σ=id) (p : ℕ) (z : Cohomology A K p) :
    pullback D A σ hσ hq L K p (pullback A D τ hτ hp K L p z)=z := by
  obtain ⟨η,rfl⟩ := classOf_surjective A K p z
  rw [pullback_classOf,pullback_classOf]
  congr 1
  apply Subtype.ext
  apply Subtype.ext
  exact ManifoldFormMaps.smoothPullback_inverse A D τ hτ σ hσ hi η.val.val

omit τ hτ hp B σ hσ hq J in
def diffeomorphismEquiv (e : N ≃ₜ M)
    (he : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ (e : N → M))
    (hi : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ (e.symm : M → N)) (p : ℕ) :
    Cohomology A K p ≃ₗ[ℂ] Cohomology D L p :=
  { pullback A D e he e.isProperMap K L p with
    invFun := pullback D A e.symm hi e.symm.isProperMap L K p
    left_inv := pullback_inverse A D e he e.isProperMap K L e.symm hi e.symm.isProperMap
      (funext e.apply_symm_apply) p
    right_inv := pullback_inverse D A e.symm hi e.symm.isProperMap L K e he e.isProperMap
      (funext e.symm_apply_apply) p }

end ANNS.ManifoldCompactDeRham
