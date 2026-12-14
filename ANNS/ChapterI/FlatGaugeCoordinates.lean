module

public import ANNS.ChapterI.FlatGaugeForms

/-! # Local coordinates of the actual global flat gauge

In each original coefficient chart the global gauge is locally constant.
The native dual form coordinates differ from the global ones by exactly
the contragredient coefficient action. No frame regularity is assumed.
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

namespace ANNS.CousinData.Cocycle

variable {G F : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [DistribMulAction G F] [SMulCommClass G ℂ F] [ContinuousSMul G F]

def dualActionCLE (g : G) : (F →L[ℂ] ℂ) ≃L[ℂ] (F →L[ℂ] ℂ) :=
  (actionCLE (F := F) g).symm.arrowCongr (ContinuousLinearEquiv.refl ℂ ℂ)

theorem dualActionCLE_apply (g : G) (ℓ : F →L[ℂ] ℂ) (v : F) :
    dualActionCLE g ℓ v=ℓ (g • v) := rfl

theorem dualActionCLE_inv (g : G) (ℓ : F →L[ℂ] ℂ) :
    dualActionCLE g⁻¹ (dualActionCLE g ℓ)=ℓ := by
  ext v
  simp only [dualActionCLE_apply,smul_inv_smul]

variable {ι E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [SimplyConnectedSpace M] [LocallyPathConnectedSpace M]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)]
    (c : Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))

def flatGaugeChart (j : A.Index) (y : E) : G :=
  c.flatGauge hc (c.cover (A.point j)).choose ((A.chart j).symm y)

theorem flatGaugeChart_locallyConstant (j : A.Index) :
    IsLocallyConstant (fun y : (A.chart j).target ↦ c.flatGaugeChart hc A j y) := by
  let i := (c.cover (A.point j)).choose
  let f : (A.chart j).target → c.U i := fun y ↦
    ⟨(A.chart j).symm y,A.coefficientCover.source_subset j ((A.chart j).map_target y.property)⟩
  have hf : Continuous f := by
    apply Continuous.subtype_mk
    exact (A.chart j).continuousOn_symm.comp_continuous continuous_subtypeVal (fun y ↦ y.property)
  exact (c.flatGauge_locallyConstant hc i).comp_continuous hf

theorem flatGaugeChart_eventually (j : A.Index) {y : E} (hy : y ∈ (A.chart j).target) :
    c.flatGaugeChart hc A j =ᶠ[𝓝 y] (fun _ ↦ c.flatGaugeChart hc A j y) := by
  rw [← map_nhds_subtypeVal_eq_nhds hy ((A.chart j).open_target.mem_nhds hy)]
  exact (c.flatGaugeChart_locallyConstant hc A j).eventually_eq ⟨y,hy⟩

theorem nativeFlatEquiv_symm_local (i : ι) {x : M} (hx : x ∈ c.U i) (v : Fin r → ℂ) :
    (c.nativeFlatEquiv hc x).symm (c.flatGauge hc i x • v)=
      ((c.flatVectorCore hc).localTriv i).symmL ℂ x v := by
  rw [← c.nativeFlatEquiv_localInverse hc i hx v,ContinuousLinearEquiv.symm_apply_apply]

variable {p : ℕ}

theorem coordinate_eq_flatCoordinate
    (η : BundleConnection.Section (E := E) (B := c.NativeFiber (F := Fin r → ℂ) hc) p)
    (j : A.Index) {y : E} (hy : y ∈ (A.chart j).target) :
    BundleConnection.coordinate A η j y=
      ConnectionForms.coefficientAction E ((Fin r → ℂ) →L[ℂ] ℂ) p
        (dualActionCLE (F := Fin r → ℂ) (c.flatGaugeChart hc A j y)).toContinuousLinearMap
        (c.flatCoordinate hc (A.chart j) η y) := by
  ext v z
  change η ((A.chart j).symm y) (ChartTangentMaps.inverseTangent (A.chart j) y ∘ v)
      ((trivializationAt (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc) (A.point j)).symmL ℂ
        ((A.chart j).symm y) z)=
    η ((A.chart j).symm y) (ChartTangentMaps.inverseTangent (A.chart j) y ∘ v)
      ((c.nativeFlatEquiv hc ((A.chart j).symm y)).symm
        (c.flatGauge hc (c.cover (A.point j)).choose ((A.chart j).symm y) • z))
  apply congrArg (η ((A.chart j).symm y) (ChartTangentMaps.inverseTangent (A.chart j) y ∘ v))
  exact (c.nativeFlatEquiv_symm_local hc (c.cover (A.point j)).choose
    (A.coefficientCover.source_subset j ((A.chart j).map_target hy)) z).symm

theorem flatCoordinate_eq_coordinate
    (η : BundleConnection.Section (E := E) (B := c.NativeFiber (F := Fin r → ℂ) hc) p)
    (j : A.Index) {y : E} (hy : y ∈ (A.chart j).target) :
    c.flatCoordinate hc (A.chart j) η y=
      ConnectionForms.coefficientAction E ((Fin r → ℂ) →L[ℂ] ℂ) p
        (dualActionCLE (F := Fin r → ℂ) (c.flatGaugeChart hc A j y)⁻¹).toContinuousLinearMap
        (BundleConnection.coordinate A η j y) := by
  rw [c.coordinate_eq_flatCoordinate hc A η j hy]
  ext v z
  change _=dualActionCLE (c.flatGaugeChart hc A j y)⁻¹
    (dualActionCLE (c.flatGaugeChart hc A j y) ((c.flatCoordinate hc (A.chart j) η y) v)) z
  rw [dualActionCLE_inv]

theorem flatCoordinate_local_smooth (f : BundleConnection.Forms A p) (j : A.Index) :
    ContDiffOn ℝ ∞ (c.flatCoordinate hc (A.chart j) ((A.formCover (Fin p)).glue f))
      (A.chart j).target := by
  intro y hy
  let L := (ConnectionForms.coefficientAction E ((Fin r → ℂ) →L[ℂ] ℂ) p
    (dualActionCLE (F := Fin r → ℂ) (c.flatGaugeChart hc A j y)⁻¹).toContinuousLinearMap).restrictScalars ℝ
  have he : c.flatCoordinate hc (A.chart j) ((A.formCover (Fin p)).glue f) =ᶠ[𝓝 y]
      (fun z ↦ L (BundleConnection.coordinate A ((A.formCover (Fin p)).glue f) j z)) := by
    filter_upwards [(A.chart j).open_target.mem_nhds hy,c.flatGaugeChart_eventually hc A j hy] with z hz hg
    rw [c.flatCoordinate_eq_coordinate hc A _ j hz,hg]
    rfl
  exact ((L.contDiff.contDiffAt.comp y ((BundleConnection.coordinate_smooth A f j).contDiffAt
    ((A.chart j).open_target.mem_nhds hy))).congr_of_eventuallyEq he).contDiffWithinAt

end ANNS.CousinData.Cocycle
