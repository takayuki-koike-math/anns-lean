module

import ANNS.ChapterI.ManifoldWedgeCurrents
import ANNS.ChapterI.ProperCurrentDifferential
import ANNS.ChapterI.CurrentPushforwardComposition
import ANNS.ChapterI.ProperIntegrationStokes

/-! Downstream use of actual LF currents: pushforward preserves closedness,
and smooth positive-degree forms act with the ANNS sign convention. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
open Set Bundle TopologicalSpace
open scoped Manifold ContDiff
open ANNS ANNS.ManifoldFormMaps ANNS.ManifoldExteriorDerivative

section Pushforward
variable {E M V N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace N] [ChartedSpace V N] [IsManifold 𝓘(ℝ,V) ∞ N] [T2Space N]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    (D : SmoothBundle.AdaptedCenters (E := V) (Fin 1 → ℂ) (Trivial N (Fin 1 → ℂ)))
    (τ : N → M) (hτ : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ τ) (hp : IsProperMap τ)
    (K : CompactExhaustion M) (L : CompactExhaustion N) {p : ℕ}

-- An arbitrary closed current, not just an integration current.
example (q r : ℕ) (T : StrongDual ℂ ((D.formCover (Fin (p+1))).TestSpace L))
    (hT : currentD D L q T=0) :
    currentD A K r (currentPushforward A D τ hτ hp K L T)=0 := by
  rw [currentPushforward_d A D τ hτ hp K L q r,hT,map_zero]
  apply ContinuousLinearMap.ext
  intro f
  change (-1 : ℂ)^(r+q)*0=0
  exact mul_zero _

-- The pullback is a continuous map of the actual LF test spaces.
example : Continuous (testPullback (p := p) A D τ hτ hp K L) :=
  (testPullback A D τ hτ hp K L).continuous
end Pushforward

section Wedge
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    {p q : ℕ} (α : Section (E := E) (M := M) p)
    (hα : ∀ j,ContDiffOn ℝ ∞ (coordinate (A.chart j) α) (A.chart j).target)
    (K : CompactExhaustion M)

example (k : ℕ) (T : StrongDual ℂ ((A.formCover (Fin (p+q))).TestSpace K))
    (η : (A.formCover (Fin q)).TestSpace K) :
    currentWedge A α hα K k T η=(-1 : ℂ)^(p*k)*T (testWedge A α hα K η) :=
  currentWedge_apply A α hα K k T η
end Wedge
