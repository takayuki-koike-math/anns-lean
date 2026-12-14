module

import ANNS.ChapterI.BundleFlatZeroDuality

/-! The caller supplies actual locally constant native frame transitions.
The connection and its square-zero proof are constructed by the library;
the total bundle is not assumed to be a product. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Bundle ANNS
open scoped ContDiff Manifold

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {r : ℕ} {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,NormedSpace ℂ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) B)
    (hflat : BundleConnection.LocallyConstantFrames A)

open BundleConnection

local instance (Γ : Atlas A) (p : ℕ) : AddCommGroup (smoothDCLM (p := p) A Γ).ker :=
  (smoothDCLM (p := p) A Γ).ker.addCommGroup
local instance (Γ : Atlas A) (p : ℕ) : Module ℂ (smoothDCLM (p := p) A Γ).ker :=
  (smoothDCLM (p := p) A Γ).ker.module

example (p : ℕ) :
    (smoothDCLM (p := p+1) A (locallyConstantAtlas A hflat)).comp
      (smoothDCLM (p := p) A (locallyConstantAtlas A hflat))=0 :=
  locallyConstantAtlas_square A hflat p

example (p q : ℕ)
    [T2Space (PositiveCohomology A (locallyConstantAtlas A hflat)
      (locallyConstantAtlas_parallel A hflat) (p+1))] :
    Function.Bijective (compactCurrentPairing A (locallyConstantAtlas A hflat)
      (locallyConstantAtlas_parallel A hflat) p q) :=
  (compactCurrentDualityEquiv A (locallyConstantAtlas A hflat)
    (locallyConstantAtlas_parallel A hflat) p q).bijective

example (q : ℕ)
    [T2Space (PositiveCohomology A (locallyConstantAtlas A hflat)
      (locallyConstantAtlas_parallel A hflat) 0)] :
    Function.Bijective (zeroCompactCurrentPairing A (locallyConstantAtlas A hflat) q) :=
  (zeroCompactCurrentDualityEquiv A (locallyConstantAtlas A hflat)
    (locallyConstantAtlas_parallel A hflat) q).bijective
