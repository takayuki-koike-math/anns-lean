module

public import ANNS.ChapterI.ManifoldPullbackNaturality
public import ANNS.ChapterI.CurrentPushforwardComposition

/-! # Identity, composition and inverse laws for actual manifold pullback

These are proved using the manifold chain rule, on the existing genuine
smooth section spaces. The resulting diffeomorphism equivalence is continuous.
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

namespace ANNS.ManifoldFormMaps
open ManifoldSimplexCurrents

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ))) {p : ℕ}

variable {V N : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace N] [ChartedSpace V N] [IsManifold 𝓘(ℝ,V) ∞ N]
    (D : SmoothBundle.AdaptedCenters (E := V) (Fin 1 → ℂ) (Trivial N (Fin 1 → ℂ)))
    (τ : N → M) (hτ : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ τ)

theorem smoothPullback_congr (τ' : N → M) (hτ' : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ τ')
    (he : τ=τ') (f : SmoothForms (m := p) A) :
    smoothPullback A D τ hτ f=smoothPullback A D τ' hτ' f := by subst τ'; rfl

variable {W P : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [TopologicalSpace P] [ChartedSpace W P] [IsManifold 𝓘(ℝ,W) ∞ P]
    (B : SmoothBundle.AdaptedCenters (E := W) (Fin 1 → ℂ) (Trivial P (Fin 1 → ℂ)))
    (σ : P → N) (hσ : ContMDiff 𝓘(ℝ,W) 𝓘(ℝ,V) ∞ σ)

omit B σ hσ in
theorem smoothPullback_inverse (σ : M → N) (hσ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ σ)
    (hi : τ ∘ σ=id) (f : SmoothForms (m := p) A) :
    smoothPullback D A σ hσ (smoothPullback A D τ hτ f)=f := by
  rw [← smoothPullback_comp A D A τ hτ σ hσ]
  rw [smoothPullback_congr A A (τ ∘ σ) (hτ.comp hσ) id contMDiff_id hi]
  exact smoothPullback_id A f

omit τ hτ B σ hσ in
def diffeomorphismEquiv (e : N ≃ₜ M)
    (he : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ (e : N → M))
    (hi : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ (e.symm : M → N)) :
    SmoothForms (m := p) A ≃L[ℂ] SmoothForms (m := p) D :=
  { smoothPullbackCLM A D e he with
    invFun := smoothPullback D A e.symm hi
    left_inv := smoothPullback_inverse A D e he e.symm hi (funext e.apply_symm_apply)
    right_inv := smoothPullback_inverse D A e.symm hi e he (funext e.symm_apply_apply)
    continuous_invFun := (smoothPullbackCLM D A e.symm hi).continuous }

end ANNS.ManifoldFormMaps
