module

public import ANNS.ChapterI.FlatDualCocycle
public import ANNS.ChapterI.FlatDualCoefficientForms
public import ANNS.ChapterI.NativePrimalForms
public import ANNS.ChapterI.AdaptedBundleSameBase
public import ANNS.ChapterI.FlatNativeBaseDomains

/-! # The dual cocycle uses precisely the original adapted coordinate domains -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 100000
set_option synthInstance.maxHeartbeats 20000
open Set Bundle
open scoped ContDiff Manifold

namespace ANNS.CousinData.Cocycle

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem dual_trivialization_baseSet (x : M) :
    (trivializationAt (Fin r → ℂ)
      ((c.dualLinearCocycle (r := r) hc).NativeFiber (F := Fin r → ℂ) (c.dualLinearCocycle_flat hc)) x).baseSet=
      (trivializationAt (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc) x).baseSet := by
  exact ((c.dualLinearCocycle (r := r) hc).native_trivialization_baseSet
    (F := Fin r → ℂ) (c.dualLinearCocycle_flat hc) x).trans
      (c.native_trivialization_baseSet (F := Fin r → ℂ) hc x).symm

abbrev dualAdaptedCenters : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ)
    ((c.dualLinearCocycle (r := r) hc).NativeFiber (F := Fin r → ℂ) (c.dualLinearCocycle_flat hc)) :=
  A.sameBase (c.dual_trivialization_baseSet hc)

def dualIndexEquiv : (c.dualAdaptedCenters hc A).Index ≃ A.Index :=
  A.sameBaseIndexEquiv (c.dual_trivialization_baseSet hc)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem dualAdaptedCenters_point (j : (c.dualAdaptedCenters hc A).Index) :
    (c.dualAdaptedCenters hc A).point j=A.point (c.dualIndexEquiv hc A j) :=
  A.sameBase_point_index (c.dual_trivialization_baseSet hc) j

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem dualAdaptedCenters_chart (j : (c.dualAdaptedCenters hc A).Index) :
    (c.dualAdaptedCenters hc A).chart j=A.chart (c.dualIndexEquiv hc A j) :=
  A.sameBase_chart_index (c.dual_trivialization_baseSet hc) j

variable {p : ℕ}

def toDualPrimalSection (η : BundleConnection.Section (E := E) (B := c.NativeFiber (F := Fin r → ℂ) hc) p) :
    BundleConnection.Primal.Section (E := E)
      (B := (c.dualLinearCocycle (r := r) hc).NativeFiber (F := Fin r → ℂ) (c.dualLinearCocycle_flat hc)) p :=
  fun x ↦ ((c.dualNativeFiberEquiv hc x).toContinuousLinearMap.restrictScalars ℝ).compContinuousAlternatingMap (η x)

def fromDualPrimalSection (η : BundleConnection.Primal.Section (E := E)
    (B := (c.dualLinearCocycle (r := r) hc).NativeFiber (F := Fin r → ℂ) (c.dualLinearCocycle_flat hc)) p) :
    BundleConnection.Section (E := E) (B := c.NativeFiber (F := Fin r → ℂ) hc) p :=
  fun x ↦ ((c.dualNativeFiberEquiv hc x).symm.toContinuousLinearMap.restrictScalars ℝ).compContinuousAlternatingMap (η x)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem toDualPrimalSection_fromDualPrimalSection
    (η : BundleConnection.Primal.Section (E := E)
      (B := (c.dualLinearCocycle (r := r) hc).NativeFiber (F := Fin r → ℂ) (c.dualLinearCocycle_flat hc)) p) :
    c.toDualPrimalSection hc (c.fromDualPrimalSection hc η)=η := by
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  exact (c.dualNativeFiberEquiv hc x).apply_symm_apply (η x v)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem fromDualPrimalSection_toDualPrimalSection
    (η : BundleConnection.Section (E := E) (B := c.NativeFiber (F := Fin r → ℂ) hc) p) :
    c.fromDualPrimalSection hc (c.toDualPrimalSection hc η)=η := by
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  exact (c.dualNativeFiberEquiv hc x).symm_apply_apply (η x v)

end ANNS.CousinData.Cocycle
