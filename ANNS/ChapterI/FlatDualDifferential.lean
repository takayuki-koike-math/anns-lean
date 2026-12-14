module

public import ANNS.ChapterI.FlatDualFormEquiv
public import ANNS.ChapterI.FlatPrimalDeRham

/-! # The actual dual connection is the actual primal connection of the dual cocycle -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
open Set Bundle Filter Topology
open scoped ContDiff Manifold

namespace ANNS.CousinData.Cocycle
open BundleConnection

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))

local instance flatDualDifferential1 (p : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance flatDualDifferential2 (p : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance flatDualDifferential3 (p : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance flatDualDifferential4 (p : ℕ) : ∀ x,AddCommGroup
    (DualFormBundle.Fiber (E := E) (c.NativeFiber (F := Fin r → ℂ) hc) (Fin p) x) := fun _ ↦ inferInstance

theorem toDualPrimalForms_d (p : ℕ) (η : Forms A p) :
    c.toDualPrimalForms hc A (smoothD A (c.nativeConnection hc A) η)=
      FlatPrimalDeRham.d (c.dualLinearCocycle (r := r) hc) (c.dualLinearCocycle_flat hc)
        (c.dualAdaptedCenters hc A) p (c.toDualPrimalForms hc A η) := by
  apply Primal.forms_ext (c.dualAdaptedCenters hc A)
  intro j y hy
  have hy₀ : y ∈ (A.chart (c.dualIndexEquiv hc A j)).target := by
    rwa [c.dualAdaptedCenters_chart hc A j] at hy
  change Primal.coordinate (c.dualAdaptedCenters hc A)
    (c.toDualPrimalSection hc ((A.formCover (Fin (p+1))).glue (smoothD A (c.nativeConnection hc A) η))) j y=
    Primal.coordinate (c.dualAdaptedCenters hc A)
      (Primal.smoothD (c.dualAdaptedCenters hc A)
        ((c.dualLinearCocycle (r := r) hc).nativePrimalConnection (c.dualLinearCocycle_flat hc)
          (c.dualAdaptedCenters hc A)) (c.toDualPrimalForms hc A η)).val j y
  rw [c.toDualPrimalSection_coordinate hc A _ j hy,
    smoothD_coordinate A (c.nativeConnection hc A) η (c.dualIndexEquiv hc A j) hy₀,
    localD_parallel A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) _ (c.dualIndexEquiv hc A j) hy₀,
    Primal.smoothD_coordinate (c.dualAdaptedCenters hc A)
      ((c.dualLinearCocycle (r := r) hc).nativePrimalConnection (c.dualLinearCocycle_flat hc)
        (c.dualAdaptedCenters hc A)) (c.toDualPrimalForms hc A η) j hy,
    (c.dualLinearCocycle (r := r) hc).nativePrimal_localD]
  have he : Primal.coordinate (c.dualAdaptedCenters hc A) (c.toDualPrimalForms hc A η).val j =ᶠ[𝓝 y]
      (fun z ↦ FlatDualCoefficients.formEquiv E (Fin p) r
        (coordinate A ((A.formCover (Fin p)).glue η) (c.dualIndexEquiv hc A j) z)) := by
    filter_upwards [((c.dualAdaptedCenters hc A).chart j).open_target.mem_nhds hy] with z hz
    exact c.toDualPrimalSection_coordinate hc A _ j hz
  rw [he.extDeriv_eq,FlatDualCoefficients.extDeriv_formEquiv r _
    (((coordinate_smooth A η (c.dualIndexEquiv hc A j)).contDiffAt
      ((A.chart (c.dualIndexEquiv hc A j)).open_target.mem_nhds hy₀)).differentiableAt (by simp))]

end ANNS.CousinData.Cocycle
