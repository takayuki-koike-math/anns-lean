module

public import ANNS.ChapterI.FlatGaugeLinear

/-! # The actual flat connection becomes the exterior derivative

Local constancy eliminates the derivative-of-gauge term. Naturality under
actual chart transitions then proves the full-chart cochain identity.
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

namespace ANNS.ConnectionForms

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    {p : ℕ}

theorem extDeriv_const_coefficientAction (L : F →L[ℂ] F) (η : E → Form E F p)
    {x : E} (hη : DifferentiableAt ℝ η x) :
    extDeriv (fun y ↦ coefficientAction E F p L (η y)) x=
      coefficientAction E F (p+1) L (extDeriv η x) := by
  simpa using extDeriv_coefficientAction E F p (fun _ ↦ L) η (differentiableAt_const L) hη

end ANNS.ConnectionForms

namespace ANNS.CousinData.Cocycle
open ChartScalarReconstruction BundleConnection

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [SimplyConnectedSpace M] [LocallyPathConnectedSpace M]
    [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)]
    (c : Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    {p : ℕ}

local instance instFlatGaugeDifferentialModelGroup (p : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance instFlatGaugeDifferentialModelComplex (p : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance instFlatGaugeDifferentialModelReal (p : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance instFlatGaugeDifferentialFiberGroup (p : ℕ) : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) (c.NativeFiber (F := Fin r → ℂ) hc) (Fin p) x) := fun _ ↦ inferInstance

theorem flatCoordinate_local_d (f : Forms A p) (j : A.Index) {y : E}
    (hy : y ∈ (A.chart j).target) :
    c.flatCoordinate hc (A.chart j) ((A.formCover (Fin (p+1))).glue
      (smoothD A (c.nativeConnection hc A) f)) y=
        extDeriv (c.flatCoordinate hc (A.chart j) ((A.formCover (Fin p)).glue f)) y := by
  let L := (dualActionCLE (F := Fin r → ℂ) (c.flatGaugeChart hc A j y)⁻¹).toContinuousLinearMap
  have he : c.flatCoordinate hc (A.chart j) ((A.formCover (Fin p)).glue f) =ᶠ[𝓝 y]
      (fun z ↦ ConnectionForms.coefficientAction E ((Fin r → ℂ) →L[ℂ] ℂ) p L
        (coordinate A ((A.formCover (Fin p)).glue f) j z)) := by
    filter_upwards [(A.chart j).open_target.mem_nhds hy,c.flatGaugeChart_eventually hc A j hy] with z hz hg
    rw [c.flatCoordinate_eq_coordinate hc A _ j hz,hg]
  rw [c.flatCoordinate_eq_coordinate hc A _ j hy,
    smoothD_coordinate A (c.nativeConnection hc A) f j hy,
    localD_parallel A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) _ j hy,
    he.extDeriv_eq,ConnectionForms.extDeriv_const_coefficientAction L _
      (((coordinate_smooth A f j).contDiffAt ((A.chart j).open_target.mem_nhds hy)).differentiableAt (by simp))]

theorem flatCoordinate_d (a : OpenPartialHomeomorph M E)
    (ha : a ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M) (f : Forms A p)
    {y : E} (hy : y ∈ a.target) :
    c.flatCoordinate hc a ((A.formCover (Fin (p+1))).glue (smoothD A (c.nativeConnection hc A) f)) y=
      extDeriv (c.flatCoordinate hc a ((A.formCover (Fin p)).glue f)) y := by
  obtain ⟨j,hj⟩ := A.modelCover.covers (a.symm y)
  let e := a.symm.trans (A.chart j)
  have he : y ∈ e.source := ⟨hy,hj⟩
  have hjy : e y ∈ (A.chart j).target := (A.chart j).map_source hj
  have heq : c.flatCoordinate hc a ((A.formCover (Fin p)).glue f) =ᶠ[𝓝 y]
      FormPullback.pullback e (c.flatCoordinate hc (A.chart j) ((A.formCover (Fin p)).glue f)) := by
    filter_upwards [e.open_source.mem_nhds he] with z hz
    exact c.flatCoordinate_transition hc a (A.chart j) ha (A.modelCover.chart_smooth j) _ hz
  rw [c.flatCoordinate_transition hc a (A.chart j) ha (A.modelCover.chart_smooth j) _ he,
    c.flatCoordinate_local_d hc A f j hjy,heq.extDeriv_eq,
    FormPullback.pullback_extDeriv e _
      (((c.flatCoordinate_local_smooth hc A f j).contDiffAt
        ((A.chart j).open_target.mem_nhds hjy)).differentiableAt (by simp))
      ((SmoothChartLocalLp.transition_smooth a (A.chart j) ha (A.modelCover.chart_smooth j)).contDiffAt
        (e.open_source.mem_nhds he))]
  rfl

theorem flatToOpen_d (a : OpenPartialHomeomorph M E)
    (ha : a ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M) (f : Forms A p) :
    c.flatToOpen hc A a ha (smoothD A (c.nativeConnection hc A) f)=
      OpenEuclideanForms.d (targetOpen a) (c.flatToOpen hc A a ha f) := by
  apply OpenEuclideanForms.ext_of_eqOn (targetOpen a)
  intro y hy
  rw [c.flatToOpen_apply hc A a ha _ hy,OpenEuclideanForms.d_apply_mem (targetOpen a) _ hy]
  have he := OpenEuclideanForms.pack_eventuallyEq (targetOpen a)
    (c.flatCoordinate hc a ((A.formCover (Fin p)).glue f)) (c.flatCoordinate_smooth hc A a ha f) hy
  exact (c.flatCoordinate_d hc A a ha f hy).trans he.extDeriv_eq.symm

theorem flatOpenEquiv_d (a : OpenPartialHomeomorph M E)
    (ha : a ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M) (hs : a.source=univ) (f : Forms A p) :
    c.flatOpenEquiv hc A a ha hs (smoothD A (c.nativeConnection hc A) f)=
      OpenEuclideanForms.d (targetOpen a) (c.flatOpenEquiv hc A a ha hs f) :=
  c.flatToOpen_d hc A a ha f

end ANNS.CousinData.Cocycle
