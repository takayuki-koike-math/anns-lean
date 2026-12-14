module

public import ANNS.ChapterI.LocalFlatGauge
public import ANNS.ChapterI.FlatNativeGlobalFrame
public import ANNS.ChapterI.NativeOpenPrimalForms

/-! # Local parallel gauges act on the original native bundle fibers and charts -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.CousinData.Cocycle.LocalFlatGauge

variable {ι X G F : Type*} [TopologicalSpace X] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [DistribMulAction G F] [SMulCommClass G ℂ F] [ContinuousSMul G F]
    {c : Cocycle ι X G} {U : Opens X} (g : LocalFlatGauge c U) (hc : c.IsFlat)

def nativeEquiv (x : X) : c.NativeFiber (F := F) hc x ≃L[ℂ] F :=
  actionCLE (F := F) (g.gauge (c.cover x).choose x)

theorem nativeEquiv_localInverse (i : ι) {x : X} (hU : x ∈ U) (hx : x ∈ c.U i) (v : F) :
    g.nativeEquiv hc x (((c.flatVectorCore hc).localTriv i).symmL ℂ x v)=g.gauge i x • v := by
  rw [(c.flatVectorCore hc).localTriv_symmL hx]
  change g.gauge (c.cover x).choose x • (c.transition (c.cover x).choose i x • v)=_
  rw [← mul_smul,g.transition _ i x hU (c.cover x).choose_spec hx]

theorem nativeEquiv_coordinate (i : ι) {x : X} (hU : x ∈ U) (hx : x ∈ c.U i) (v : F) :
    ((c.flatVectorCore hc).localTriv i).continuousLinearMapAt ℂ x ((g.nativeEquiv hc x).symm v)=
      (g.gauge i x)⁻¹ • v := by
  rw [(c.flatVectorCore hc).localTriv_continuousLinearMapAt hx]
  change c.transition i (c.cover x).choose x • ((g.gauge (c.cover x).choose x)⁻¹ • v)=_
  have h := congrArg (fun z : G ↦ (g.gauge i x)⁻¹*z*(g.gauge (c.cover x).choose x)⁻¹)
    (g.transition i (c.cover x).choose x hU hx (c.cover x).choose_spec)
  simp only [← mul_assoc,inv_mul_cancel,one_mul] at h
  rw [← mul_smul,h,mul_assoc,mul_inv_cancel,mul_one]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))

def chartGauge (j : A.Index) (y : E) : G :=
  g.gauge (c.cover (A.point j)).choose ((A.chart j).symm y)

theorem chartGauge_locallyConstant (j : A.Index) :
    IsLocallyConstant (fun y : BundleConnection.Primal.Open.domain A U j ↦ g.chartGauge hc A j y) := by
  let i := (c.cover (A.point j)).choose
  let f : BundleConnection.Primal.Open.domain A U j → ↥((U : Set X) ∩ c.U i) :=
    fun y ↦ ⟨(A.chart j).symm y,y.property.2,
      A.coefficientCover.source_subset j ((A.chart j).map_target y.property.1)⟩
  have hf : Continuous f := by
    apply Continuous.subtype_mk
    exact (A.chart j).continuousOn_symm.comp_continuous continuous_subtypeVal (fun y ↦ y.property.1)
  exact (g.locally_constant i).comp_continuous hf

theorem chartGauge_eventually (j : A.Index) {y : E} (hy : y ∈ BundleConnection.Primal.Open.domain A U j) :
    g.chartGauge hc A j =ᶠ[𝓝 y] (fun _ ↦ g.chartGauge hc A j y) := by
  rw [← map_nhds_subtypeVal_eq_nhds hy ((BundleConnection.Primal.Open.domain A U j).isOpen.mem_nhds hy)]
  exact (g.chartGauge_locallyConstant hc A j).eventually_eq ⟨y,hy⟩

end ANNS.CousinData.Cocycle.LocalFlatGauge
