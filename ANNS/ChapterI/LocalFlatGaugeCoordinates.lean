module

public import ANNS.ChapterI.LocalFlatGaugePrimalForms
public import ANNS.ChapterI.NativeOpenFlatComplex
public import ANNS.ChapterI.FlatGaugeDifferential
public import ANNS.ChapterI.ScalarOpenChartRegularity

/-! # The actual connection becomes the exterior derivative in a local parallel frame -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.CousinData.Cocycle.LocalFlatGauge
open BundleConnection

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] {c : Cocycle ι M G} {U : Opens M}
    (g : LocalFlatGauge c U) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    {p : ℕ}

theorem primalCoordinate_eq_flatPrimalCoordinate
    (η : Primal.Section (E := E) (B := c.NativeFiber (F := Fin r → ℂ) hc) p)
    (j : A.Index) {y : E} (hy : y ∈ Primal.Open.domain A U j) :
    Primal.coordinate A η j y=
      ConnectionForms.coefficientAction E (Fin r → ℂ) p
        (actionCLE (F := Fin r → ℂ) (g.chartGauge hc A j y)⁻¹).toContinuousLinearMap
        (g.flatPrimalCoordinate hc (A.chart j) η y) := by
  apply ContinuousAlternatingMap.ext
  intro v
  have h := g.nativeEquiv_coordinate hc (c.cover (A.point j)).choose hy.2
    (A.coefficientCover.source_subset j ((A.chart j).map_target hy.1))
    (g.nativeEquiv hc ((A.chart j).symm y)
      (η ((A.chart j).symm y) (ChartTangentMaps.inverseTangent (A.chart j) y ∘ v)))
  rw [ContinuousLinearEquiv.symm_apply_apply] at h
  exact h

theorem flatPrimalCoordinate_eq_primalCoordinate
    (η : Primal.Section (E := E) (B := c.NativeFiber (F := Fin r → ℂ) hc) p)
    (j : A.Index) {y : E} (hy : y ∈ Primal.Open.domain A U j) :
    g.flatPrimalCoordinate hc (A.chart j) η y=
      ConnectionForms.coefficientAction E (Fin r → ℂ) p
        (actionCLE (F := Fin r → ℂ) (g.chartGauge hc A j y)).toContinuousLinearMap
        (Primal.coordinate A η j y) := by
  rw [g.primalCoordinate_eq_flatPrimalCoordinate hc A η j hy]
  apply ContinuousAlternatingMap.ext
  intro v
  change _=g.chartGauge hc A j y • ((g.chartGauge hc A j y)⁻¹ •
    (g.flatPrimalCoordinate hc (A.chart j) η y v))
  rw [smul_inv_smul]

theorem flatPrimalCoordinate_smoothOn (η : Primal.Open.Space A U p) (j : A.Index) :
    ContDiffOn ℝ ∞ (g.flatPrimalCoordinate hc (A.chart j) η.val) (Primal.Open.domain A U j) := by
  intro y hy
  let L := (ConnectionForms.coefficientAction E (Fin r → ℂ) p
    (actionCLE (F := Fin r → ℂ) (g.chartGauge hc A j y)).toContinuousLinearMap).restrictScalars ℝ
  have he : g.flatPrimalCoordinate hc (A.chart j) η.val =ᶠ[𝓝 y]
      (fun z ↦ L (Primal.coordinate A η.val j z)) := by
    filter_upwards [(Primal.Open.domain A U j).isOpen.mem_nhds hy,g.chartGauge_eventually hc A j hy] with z hz hg
    rw [g.flatPrimalCoordinate_eq_primalCoordinate hc A _ j hz,hg]
    rfl
  exact ((L.contDiff.contDiffAt.comp y ((η.property.1 j).contDiffAt
    ((Primal.Open.domain A U j).isOpen.mem_nhds hy))).congr_of_eventuallyEq he).contDiffWithinAt

theorem flatPrimalCoordinate_open_d (η : Primal.Open.Space A U p) (j : A.Index) {y : E}
    (hy : y ∈ Primal.Open.domain A U j) :
    g.flatPrimalCoordinate hc (A.chart j) (NativeOpenFlat.d c hc A U p η).val y=
      extDeriv (g.flatPrimalCoordinate hc (A.chart j) η.val) y := by
  let L := (actionCLE (F := Fin r → ℂ) (g.chartGauge hc A j y)).toContinuousLinearMap
  have he : g.flatPrimalCoordinate hc (A.chart j) η.val =ᶠ[𝓝 y]
      (fun z ↦ ConnectionForms.coefficientAction E (Fin r → ℂ) p L (Primal.coordinate A η.val j z)) := by
    filter_upwards [(Primal.Open.domain A U j).isOpen.mem_nhds hy,g.chartGauge_eventually hc A j hy] with z hz hg
    rw [g.flatPrimalCoordinate_eq_primalCoordinate hc A _ j hz,hg]
  rw [g.flatPrimalCoordinate_eq_primalCoordinate hc A _ j hy]
  change ConnectionForms.coefficientAction E (Fin r → ℂ) (p+1) L
    (Primal.coordinate A (Primal.Open.d A (c.nativePrimalConnection hc A) U p η).val j y)=_
  rw [Primal.Open.d_coordinate A (c.nativePrimalConnection hc A) U η j hy,
    c.nativePrimal_localD,he.extDeriv_eq,ConnectionForms.extDeriv_const_coefficientAction L _
      (((η.property.1 j).contDiffAt ((Primal.Open.domain A U j).isOpen.mem_nhds hy)).differentiableAt (by simp))]

theorem flatPrimalCoordinate_open_d_any (a : OpenPartialHomeomorph M E)
    (ha : a ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M) (η : Primal.Open.Space A U p)
    {y : E} (hy : y ∈ ManifoldExteriorDerivative.openCoordinateDomain U a) :
    g.flatPrimalCoordinate hc a (NativeOpenFlat.d c hc A U p η).val y=
      extDeriv (g.flatPrimalCoordinate hc a η.val) y := by
  obtain ⟨j,hj⟩ := A.modelCover.covers (a.symm y)
  let e := a.symm.trans (A.chart j)
  have he : y ∈ e.source := ⟨hy.1,hj⟩
  have hjy : e y ∈ Primal.Open.domain A U j :=
    ⟨(A.chart j).map_source hj,by
      change (A.chart j).symm ((A.chart j) (a.symm y)) ∈ U
      rw [(A.chart j).left_inv hj]
      exact hy.2⟩
  have heq : g.flatPrimalCoordinate hc a η.val =ᶠ[𝓝 y]
      FormPullback.pullback e (g.flatPrimalCoordinate hc (A.chart j) η.val) := by
    filter_upwards [e.open_source.mem_nhds he] with z hz
    exact g.flatPrimalCoordinate_transition hc a (A.chart j) ha (A.modelCover.chart_smooth j) _ hz
  rw [g.flatPrimalCoordinate_transition hc a (A.chart j) ha (A.modelCover.chart_smooth j) _ he,
    g.flatPrimalCoordinate_open_d hc A η j hjy,heq.extDeriv_eq,
    FormPullback.pullback_extDeriv e _
      (((g.flatPrimalCoordinate_smoothOn hc A η j).contDiffAt
        ((Primal.Open.domain A U j).isOpen.mem_nhds hjy)).differentiableAt (by simp))
      ((SmoothChartLocalLp.transition_smooth a (A.chart j) ha (A.modelCover.chart_smooth j)).contDiffAt
        (e.open_source.mem_nhds he))]
  rfl

end ANNS.CousinData.Cocycle.LocalFlatGauge
