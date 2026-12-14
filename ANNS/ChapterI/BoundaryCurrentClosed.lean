module

public import ANNS.ChapterI.BoundaryRegionCurrents

/-! # The geometric boundary current is closed

The boundary current was identified with actual outward face integrals. Its
second boundary vanishes by the proved square-zero test exterior differential.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
open Set Bundle TopologicalSpace MeasureTheory
open scoped Manifold ContDiff

namespace ANNS.ManifoldPullback
open ManifoldExteriorDerivative BoxFormStokes

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    {p : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (Model (p+1)) N]
    [IsManifold 𝓘(ℝ,Model (p+1)) ∞ N] [T2Space N] [SigmaCompactSpace N]
    (τ : N → M) (hτ : ContMDiff 𝓘(ℝ,Model (p+1)) 𝓘(ℝ,E) ∞ τ) (hp : IsProperMap τ)
    {J : Type*} (c : J → OpenPartialHomeomorph N (Model (p+1))) (O : OrientedAtlasIntegral.OrientedCover c)
    {Ω : Set N} (R : BoundaryDomainCharts c Ω) (K : CompactExhaustion M)

local instance instBoundaryCurrentClosed1 (a : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin a)) := inferInstance
local instance instBoundaryCurrentClosed2 (a : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin a)) := inferInstance
local instance instBoundaryCurrentClosed3 (a : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin a)) := inferInstance
local instance instBoundaryCurrentClosed4 (a : ℕ) : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) (Trivial M (Fin 1 → ℂ)) (Fin a) x) :=
  fun _ ↦ inferInstance

theorem properBoundaryCurrent_testD (f : (A.formCover (Fin p)).TestSpace K) :
    properBoundaryCurrent A τ hτ hp c O R K (testDCLM A K f)=0 := by
  change properRegionCurrent A τ hτ (Pi.basisFun ℝ (Fin (p+1+1))) volume c O R.toRegionCharts hp K
    (testDCLM A K (testDCLM A K f))=0
  rw [testD_square,map_zero]

theorem properBoundaryCurrent_closed (q : ℕ) :
    currentD A K q (properBoundaryCurrent A τ hτ hp c O R K)=0 := by
  apply ContinuousLinearMap.ext
  intro f
  rw [currentD_apply,properBoundaryCurrent_testD A τ hτ hp c O R K f,mul_zero]
  rfl

end ANNS.ManifoldPullback
