module

public import ANNS.ChapterII.BundleSheafContinuousMap
public import ANNS.ChapterII.BundleSheafSmoothMap

/-! # ANNS II.3.108. Proposition II.3.108 via the long exact cohomology sequence of the actual section sheaves. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.BundleSections

open Bundle Filter Topology
open scoped Manifold ContDiff
open Descent.Frame
variable {S : TopCat.{0}} {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {V : S → Type} [∀ x, AddCommGroup (V x)] [∀ x, TopologicalSpace (V x)]
    [∀ x, Module ℂ (V x)] [TopologicalSpace (TotalSpace F V)]
    [FiberBundle F V] [VectorBundle ℂ F V]
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {W : S → Type} [∀ x, AddCommGroup (W x)] [∀ x, TopologicalSpace (W x)]
    [∀ x, Module ℂ (W x)] [TopologicalSpace (TotalSpace G W)]
    [FiberBundle G W] [VectorBundle ℂ G W]

open Splitting FunctionRegularity

variable [FiniteDimensional ℂ F] [FiniteDimensional ℂ G] [T2Space S]
    {q : ∀ x, V x →L[ℂ] W x}

/-- Lift the identity in the sheaf of continuous morphisms and evaluate the lift on fibres. -/
theorem proposition_3_108_i [ParacompactSpace S]
    (h : Continuous (bundleMap F G q)) (hs : ∀ x, Function.Surjective (q x)) :
    ∃ s : (x : S) → W x →L[ℂ] V x, Continuous (bundleMap G F s) ∧
      Function.RightInverse (bundleMap G F s) (bundleMap F G q) ∧
      ∀ x, IsCompl (q x).toLinearMap.ker (s x).toLinearMap.range := by
  have hq := compatible_continuous h
  obtain ⟨c,hc,e⟩ := hq.proposition_3_108_fibers continuous_framed continuous_framed
    (continuous_partitions S) continuous_local hs
  refine ⟨onFibers G F c,hc.continuous,?_,fun x ↦ complement _ _ (e x)⟩
  rintro ⟨x,w⟩
  exact congrArg (TotalSpace.mk' G x) (e x w)

variable [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    [∀ x, Module ℝ (V x)]
    [VectorBundle ℝ F V]
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [ChartedSpace H S]
    [NormedSpace ℝ G] [IsScalarTower ℝ ℂ G]
    [∀ x, Module ℝ (W x)]
    [VectorBundle ℝ G W]

variable [IsManifold 𝓘(ℝ,H) ∞ S] [FiniteDimensional ℝ H] [SigmaCompactSpace S]
    [ContMDiffVectorBundle ∞ F V 𝓘(ℝ,H)] [ContMDiffVectorBundle ∞ G W 𝓘(ℝ,H)]

/-- No metric, real splitting, or prior choice of smooth local lifts is used here. -/
theorem proposition_3_108_ii
    (h : ContMDiff (𝓘(ℝ,H).prod 𝓘(ℝ,F)) (𝓘(ℝ,H).prod 𝓘(ℝ,G)) ∞ (bundleMap F G q))
    (hs : ∀ x, Function.Surjective (q x)) :
    ∃ s : (x : S) → W x →L[ℂ] V x,
      ContMDiff (𝓘(ℝ,H).prod 𝓘(ℝ,G)) (𝓘(ℝ,H).prod 𝓘(ℝ,F)) ∞ (bundleMap G F s) ∧
      Function.RightInverse (bundleMap G F s) (bundleMap F G q) ∧
      ∀ x, IsCompl (q x).toLinearMap.ker (s x).toLinearMap.range := by
  let : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace H S
  have hq := compatible_smooth h
  obtain ⟨c,hc,e⟩ := hq.proposition_3_108_fibers smooth_framed smooth_framed
    (smooth_partitions 𝓘(ℝ,H) S) smooth_local hs
  refine ⟨onFibers G F c,hc.smooth,?_,fun x ↦ complement _ _ (e x)⟩
  rintro ⟨x,w⟩
  exact congrArg (TotalSpace.mk' G x) (e x w)

end ANNS.ChapterII.Ringed.BundleSections
