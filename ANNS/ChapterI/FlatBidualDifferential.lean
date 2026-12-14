module

public import ANNS.ChapterI.FlatBidualForms
public import ANNS.ChapterI.FlatPrimalDeRham

/-! # The canonical bidual map intertwines the actual connection differentials -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 100000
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
    {p : ℕ}

local instance bidualDifferentialModelGroup (k : ℕ) : NormedAddCommGroup
    (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin k)) := inferInstance
local instance bidualDifferentialModelComplex (k : ℕ) : NormedSpace ℂ
    (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin k)) := inferInstance
local instance bidualDifferentialModelReal (k : ℕ) : NormedSpace ℝ
    (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin k)) := inferInstance
local instance bidualDifferentialFiberGroup (k : ℕ) : ∀ x,AddCommGroup
    (DualFormBundle.Fiber (E := E) ((c.dualLinearCocycle (r := r) hc).NativeFiber
      (F := Fin r → ℂ) (c.dualLinearCocycle_flat hc)) (Fin k) x) := fun _ ↦ inferInstance

theorem fromBidualForms_d (p : ℕ) (η : Forms (c.dualAdaptedCenters hc A) p) :
    c.fromBidualForms hc A
      (smoothD (c.dualAdaptedCenters hc A)
        ((c.dualLinearCocycle (r := r) hc).nativeConnection (c.dualLinearCocycle_flat hc) (c.dualAdaptedCenters hc A)) η)=
      FlatPrimalDeRham.d c hc A p (c.fromBidualForms hc A η) := by
  apply Primal.forms_ext A
  intro j y hy
  let jD := (c.dualIndexEquiv hc A).symm j
  have hyD : y ∈ ((c.dualAdaptedCenters hc A).chart jD).target := by
    rw [c.dualAdaptedCenters_chart,Equiv.apply_symm_apply]
    exact hy
  change Primal.coordinate A
    (c.fromBidualSection hc (((c.dualAdaptedCenters hc A).formCover (Fin (p+1))).glue
      (smoothD (c.dualAdaptedCenters hc A)
        ((c.dualLinearCocycle (r := r) hc).nativeConnection (c.dualLinearCocycle_flat hc) (c.dualAdaptedCenters hc A)) η))) j y=
    Primal.coordinate A (Primal.smoothD A (c.nativePrimalConnection hc A) (c.fromBidualForms hc A η)).val j y
  rw [c.fromBidualSection_coordinate hc A _ j hy,
    smoothD_coordinate (c.dualAdaptedCenters hc A)
      ((c.dualLinearCocycle (r := r) hc).nativeConnection (c.dualLinearCocycle_flat hc) (c.dualAdaptedCenters hc A)) η jD hyD,
    localD_parallel (c.dualAdaptedCenters hc A)
      ((c.dualLinearCocycle (r := r) hc).nativeConnection (c.dualLinearCocycle_flat hc) (c.dualAdaptedCenters hc A))
      ((c.dualLinearCocycle (r := r) hc).nativeConnection_parallel (c.dualLinearCocycle_flat hc) (c.dualAdaptedCenters hc A)) _ jD hyD,
    Primal.smoothD_coordinate A (c.nativePrimalConnection hc A) (c.fromBidualForms hc A η) j hy,
    c.nativePrimal_localD]
  have he : Primal.coordinate A (c.fromBidualForms hc A η).val j =ᶠ[𝓝 y]
      (fun z ↦ FlatDualCoefficients.formEquiv E (Fin p) r
        (coordinate (c.dualAdaptedCenters hc A) (((c.dualAdaptedCenters hc A).formCover (Fin p)).glue η) jD z)) := by
    filter_upwards [(A.chart j).open_target.mem_nhds hy] with z hz
    exact c.fromBidualSection_coordinate hc A _ j hz
  rw [he.extDeriv_eq,FlatDualCoefficients.extDeriv_formEquiv r _
    (((coordinate_smooth (c.dualAdaptedCenters hc A) η jD).contDiffAt
      (((c.dualAdaptedCenters hc A).chart jD).open_target.mem_nhds hyD)).differentiableAt (by simp))]

end ANNS.CousinData.Cocycle
