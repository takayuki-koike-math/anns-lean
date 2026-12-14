module

public import ANNS.Foundations
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Complex bundle coordinate changes over a real smooth base

Scalar restriction is an injective linear map between finite-dimensional real
operator spaces. A continuous linear left inverse transfers real smoothness
back to the complex operator space. No holomorphic base is required.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
open Set Function Bundle Topology
open scoped ContDiff Manifold

namespace ANNS.ComplexBundle

variable (F G : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
    [IsScalarTower ℝ ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G] [NormedSpace ℝ G]
    [IsScalarTower ℝ ℂ G] [FiniteDimensional ℂ F] [FiniteDimensional ℂ G]

def recoverComplexLinearMap : (F →L[ℝ] G) →L[ℝ] (F →L[ℂ] G) := by
  letI : FiniteDimensional ℝ F := Module.Finite.trans ℂ F
  letI : FiniteDimensional ℝ G := Module.Finite.trans ℂ G
  exact ((ContinuousLinearMap.restrictScalarsIsometry ℂ F G ℝ ℝ).toLinearMap.leftInverse).toContinuousLinearMap

theorem recoverComplexLinearMap_restrict (L : F →L[ℂ] G) :
    recoverComplexLinearMap F G (L.restrictScalars ℝ)=L := by
  exact LinearMap.leftInverse_apply_of_inj
    (LinearMap.ker_eq_bot.mpr (ContinuousLinearMap.restrictScalarsIsometry ℂ F G ℝ ℝ).injective) L

variable {F G}
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω} {s : Set M}

theorem contMDiffOn_complexLinearMap (f : M → F →L[ℂ] G)
    (h : ContMDiffOn I 𝓘(ℝ,F →L[ℝ] G) n (fun x ↦ (f x).restrictScalars ℝ) s) :
    ContMDiffOn I 𝓘(ℝ,F →L[ℂ] G) n f s := by
  intro x hx
  have hc := (recoverComplexLinearMap F G).contDiff.comp_contMDiffWithinAt (h x hx)
  simpa only [Function.comp_def,recoverComplexLinearMap_restrict] using hc

end ANNS.ComplexBundle
