module

public import ANNS.ChapterI.ManifoldCurrentComplex
public import ANNS.ChapterI.ManifoldCompactPullback

/-! # Actual proper pushforward and diffeomorphism invariance of LF-current cohomology

The maps are induced by continuous tangent pullbacks on the native LF test
spaces. Their inverses use the proved smooth pullback inverse identities.
Compact-exhaustion independence is included at the quotient level.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Function Bundle TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.ManifoldCurrents
open ManifoldFormMaps

variable {E M V N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace N] [T2Space N] [ChartedSpace V N] [IsManifold 𝓘(ℝ,V) ∞ N]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    (D : SmoothBundle.AdaptedCenters (E := V) (Fin 1 → ℂ) (Trivial N (Fin 1 → ℂ)))
    (K : CompactExhaustion M) (L : CompactExhaustion N)

local instance instManifoldCurrentFunctorAddA : ∀ p,AddCommGroup (ManifoldCompactDeRham.Space A K p) := fun _ ↦ inferInstance
local instance instManifoldCurrentFunctorModuleA : ∀ p,Module ℂ (ManifoldCompactDeRham.Space A K p) := fun _ ↦ inferInstance
local instance instManifoldCurrentFunctorTopologyA : ∀ p,TopologicalSpace (ManifoldCompactDeRham.Space A K p) := fun _ ↦ inferInstance
local instance instManifoldCurrentFunctorAddD : ∀ p,AddCommGroup (ManifoldCompactDeRham.Space D L p) := fun _ ↦ inferInstance
local instance instManifoldCurrentFunctorModuleD : ∀ p,Module ℂ (ManifoldCompactDeRham.Space D L p) := fun _ ↦ inferInstance
local instance instManifoldCurrentFunctorTopologyD : ∀ p,TopologicalSpace (ManifoldCompactDeRham.Space D L p) := fun _ ↦ inferInstance

def properPushforward (τ : N → M) (hτ : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ τ)
    (hp : IsProperMap τ) (p : ℕ) : Cohomology D L p →ₗ[ℂ] Cohomology A K p :=
  ContinuousDualComplex.cohomologyMap (testDifferential A K) (testDifferential D L)
    (testDifferential_square A K) (testDifferential_square D L)
    (fun _ ↦ testPullback A D τ hτ hp K L) (fun _ η ↦ testPullback_d A D τ hτ hp K L η) p

def diffeomorphismEquiv (e : N ≃ₜ M)
    (he : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ (e : N → M))
    (hi : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ (e.symm : M → N)) (p : ℕ) :
    Cohomology D L p ≃ₗ[ℂ] Cohomology A K p :=
  ContinuousDualComplex.cohomologyEquiv (testDifferential A K) (testDifferential D L)
    (testDifferential_square A K) (testDifferential_square D L)
    (fun _ ↦ testPullback A D e he e.isProperMap K L)
    (fun _ η ↦ testPullback_d A D e he e.isProperMap K L η)
    (fun _ ↦ testPullback D A e.symm hi e.symm.isProperMap L K)
    (fun _ η ↦ testPullback_d D A e.symm hi e.symm.isProperMap L K η)
    (fun _ η ↦ Subtype.ext (smoothPullback_inverse D A e.symm hi e he (funext e.symm_apply_apply) η.val))
    (fun _ η ↦ Subtype.ext (smoothPullback_inverse A D e he e.symm hi (funext e.apply_symm_apply) η.val)) p

omit D L in
def changeExhaustion (J : CompactExhaustion M) (p : ℕ) : Cohomology A K p ≃ₗ[ℂ] Cohomology A J p :=
  (ContinuousDualComplex.cohomologyEquiv (testDifferential A K) (testDifferential A J)
    (testDifferential_square A K) (testDifferential_square A J)
    (fun p ↦ ((A.formCover (Fin p)).changeExhaustion K J).toContinuousLinearMap)
    (fun _ _ ↦ Subtype.ext rfl)
    (fun p ↦ ((A.formCover (Fin p)).changeExhaustion J K).toContinuousLinearMap)
    (fun _ _ ↦ Subtype.ext rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) p).symm

end ANNS.ManifoldCurrents
