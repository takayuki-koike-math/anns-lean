module

public import ANNS.ChapterI.FlatDualAdaptedCover
public import ANNS.ChapterI.FlatNativeCoordinateFormula

/-! # The original dual-form coordinates equal the dual cocycle's primal coordinates -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 150000
set_option synthInstance.maxHeartbeats 200000
open Set Bundle
open scoped ContDiff Manifold

namespace ANNS.CousinData.Cocycle
open BundleConnection

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    {p : ℕ}

local instance flatDualFormCoordinates1 (k : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin k)) := inferInstance
local instance flatDualFormCoordinates2 (k : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin k)) := inferInstance
local instance flatDualFormCoordinates3 (k : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin k)) := inferInstance
local instance flatDualFormCoordinates4 (k : ℕ) : ∀ x,AddCommGroup
    (DualFormBundle.Fiber (E := E) (c.NativeFiber (F := Fin r → ℂ) hc) (Fin k) x) := fun _ ↦ inferInstance

theorem toDualPrimalSection_coordinate (η : Section (E := E) (B := c.NativeFiber (F := Fin r → ℂ) hc) p)
    (j : (c.dualAdaptedCenters hc A).Index) {y : E}
    (hy : y ∈ ((c.dualAdaptedCenters hc A).chart j).target) :
    Primal.coordinate (c.dualAdaptedCenters hc A) (c.toDualPrimalSection hc η) j y=
      FlatDualCoefficients.formEquiv E (Fin p) r (coordinate A η (c.dualIndexEquiv hc A j) y) := by
  apply ContinuousAlternatingMap.ext
  intro v
  funext i
  let j₀ := c.dualIndexEquiv hc A j
  have hy₀ : y ∈ (A.chart j₀).target := by
    rwa [c.dualAdaptedCenters_chart hc A j] at hy
  let x := (chartAt E (A.point j₀)).symm y
  let k := (c.cover (A.point j₀)).choose
  have hx : x ∈ c.U k := A.coefficientCover.source_subset j₀ ((A.chart j₀).map_target hy₀)
  have hx' : (chartAt E ((c.dualAdaptedCenters hc A).point j)).symm y ∈
      (c.dualLinearCocycle (r := r) hc).U
        ((c.dualLinearCocycle (r := r) hc).cover ((c.dualAdaptedCenters hc A).point j)).choose := by
    rw [c.dualAdaptedCenters_point hc A j]
    exact hx
  rw [FlatDualCoefficients.formEquiv_apply,FlatDualCoefficients.coordinates_apply,
    c.nativeDual_coordinate_apply_of_base hc A η j₀ y hx v (Pi.single i 1),
    (c.dualLinearCocycle (r := r) hc).nativePrimal_coordinate_apply_of_base
      (c.dualLinearCocycle_flat hc) (c.dualAdaptedCenters hc A) (c.toDualPrimalSection hc η) j y hx' v,
    c.dualAdaptedCenters_point hc A j]
  change (FlatDualCoefficients.dualGroupMap G r (c.transition k (c.cover x).choose x) •
      FlatDualCoefficients.coordinates r (η x (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E (A.point j₀)).symm y ∘ v))) i=
    η x (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E (A.point j₀)).symm y ∘ v)
      (c.transition (c.cover x).choose k x • Pi.single i 1)
  rw [FlatDualCoefficients.dualGroup_coordinate,
    c.transition_inverse k (c.cover x).choose hx (c.cover x).choose_spec]
  rfl

theorem fromDualPrimalSection_coordinate (η : Primal.Section (E := E)
    (B := (c.dualLinearCocycle (r := r) hc).NativeFiber (F := Fin r → ℂ) (c.dualLinearCocycle_flat hc)) p)
    (j : A.Index) {y : E} (hy : y ∈ (A.chart j).target) :
    coordinate A (c.fromDualPrimalSection hc η) j y=
      (FlatDualCoefficients.formEquiv E (Fin p) r).symm
        (Primal.coordinate (c.dualAdaptedCenters hc A) η ((c.dualIndexEquiv hc A).symm j) y) := by
  apply (FlatDualCoefficients.formEquiv E (Fin p) r).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  have hy' : y ∈ ((c.dualAdaptedCenters hc A).chart ((c.dualIndexEquiv hc A).symm j)).target := by
    rw [c.dualAdaptedCenters_chart,Equiv.apply_symm_apply]
    exact hy
  have h := c.toDualPrimalSection_coordinate hc A (c.fromDualPrimalSection hc η)
    ((c.dualIndexEquiv hc A).symm j) hy'
  rw [toDualPrimalSection_fromDualPrimalSection,Equiv.apply_symm_apply] at h
  exact h.symm

end ANNS.CousinData.Cocycle
