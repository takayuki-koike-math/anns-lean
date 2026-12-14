module

public import ANNS.ChapterI.BundleFlatComplex
public import Mathlib.Topology.LocallyConstant.Basic

/-! # Locally constant frame transitions construct the actual flat connection

Local constancy is imposed only on the actual overlap, not on a chosen
extension outside it. The derivative vanishes on that open overlap, so
the connection gauge identity and square-zero are conclusions.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle
open scoped ContDiff Manifold

namespace ANNS.BundleConnection

theorem fderiv_zero_of_locallyConstant_restrict
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} (hU : IsOpen U)
    {f : E → F} (hf : IsLocallyConstant (fun x : U ↦ f x)) {y : E} (hy : y ∈ U) :
    fderiv ℝ f y=0 := by
  have he : f =ᶠ[𝓝 y] (fun _ ↦ f y) := by
    rw [← map_nhds_subtypeVal_eq_nhds hy (hU.mem_nhds hy)]
    exact hf.eventually_eq ⟨y,hy⟩
  rw [he.fderiv_eq]
  exact (hasFDerivAt_const (𝕜 := ℝ) (f y) y).fderiv

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {r : ℕ} {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,NormedSpace ℂ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) B)

def LocallyConstantFrames : Prop := ∀ j k,IsLocallyConstant
  (fun y : (A.coefficientCover.mixedTransition A.coefficientCover j k).source ↦
    A.coefficientCover.dualFrameChange A.coefficientCover j k y)

omit [∀ x,NormedSpace ℝ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
  [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)] in
theorem locallyConstantFrames_derivative (hflat : LocallyConstantFrames A) (j k : A.Index)
    {y : E} (hy : y ∈ (A.coefficientCover.mixedTransition A.coefficientCover j k).source) :
    fderiv ℝ (A.coefficientCover.dualFrameChange A.coefficientCover j k) y=0 :=
  fderiv_zero_of_locallyConstant_restrict
    (A.coefficientCover.mixedTransition A.coefficientCover j k).open_source (hflat j k) hy

def locallyConstantAtlas (hflat : LocallyConstantFrames A) : Atlas A :=
  zeroAtlas A (fun j k _ hy ↦ locallyConstantFrames_derivative A hflat j k hy)

omit [∀ x,NormedSpace ℝ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
  [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)] in
theorem locallyConstantAtlas_parallel (hflat : LocallyConstantFrames A) :
    ParallelFrames A (locallyConstantAtlas A hflat) := zeroAtlas_parallel A _

theorem locallyConstantAtlas_square (hflat : LocallyConstantFrames A) (p : ℕ) :
    (smoothDCLM (p := p+1) A (locallyConstantAtlas A hflat)).comp
      (smoothDCLM (p := p) A (locallyConstantAtlas A hflat))=0 :=
  smoothDCLM_square_parallel A _ (locallyConstantAtlas_parallel A hflat) p

end ANNS.BundleConnection
