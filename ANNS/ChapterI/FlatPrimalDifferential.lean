module

public import ANNS.ChapterI.FlatPrimalLinear
public import ANNS.ChapterI.FlatPrimalConnection
public import ANNS.ChapterI.FlatGaugeDifferential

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

namespace ANNS.CousinData.Cocycle
open ChartScalarReconstruction BundleConnection.Primal

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [SimplyConnectedSpace M] [LocallyPathConnectedSpace M]
    [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)]
    (c : Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    {p : ℕ}

theorem flatPrimalCoordinate_local_d (f : Forms A p) (j : A.Index) {y : E}
    (hy : y ∈ (A.chart j).target) :
    c.flatPrimalCoordinate hc (A.chart j) (smoothD A (c.nativePrimalConnection hc A) f).val y=
        extDeriv (c.flatPrimalCoordinate hc (A.chart j) f.val) y := by
  let L := (actionCLE (F := Fin r → ℂ) (c.flatGaugeChart hc A j y)).toContinuousLinearMap
  have he : c.flatPrimalCoordinate hc (A.chart j) f.val =ᶠ[𝓝 y]
      (fun z ↦ ConnectionForms.coefficientAction E (Fin r → ℂ) p L
        (coordinate A f.val j z)) := by
    filter_upwards [(A.chart j).open_target.mem_nhds hy,c.flatGaugeChart_eventually hc A j hy] with z hz hg
    rw [c.flatPrimalCoordinate_eq_primalCoordinate hc A _ j hz,hg]
  rw [c.flatPrimalCoordinate_eq_primalCoordinate hc A _ j hy,
    smoothD_coordinate A (c.nativePrimalConnection hc A) f j hy,
    c.nativePrimal_localD hc A p _ j y,
    he.extDeriv_eq,ConnectionForms.extDeriv_const_coefficientAction L _
      (((f.property j).contDiffAt ((A.chart j).open_target.mem_nhds hy)).differentiableAt (by simp))]

theorem flatPrimalCoordinate_d (a : OpenPartialHomeomorph M E)
    (ha : a ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M) (f : Forms A p)
    {y : E} (hy : y ∈ a.target) :
    c.flatPrimalCoordinate hc a (smoothD A (c.nativePrimalConnection hc A) f).val y=
      extDeriv (c.flatPrimalCoordinate hc a f.val) y := by
  obtain ⟨j,hj⟩ := A.modelCover.covers (a.symm y)
  let e := a.symm.trans (A.chart j)
  have he : y ∈ e.source := ⟨hy,hj⟩
  have hjy : e y ∈ (A.chart j).target := (A.chart j).map_source hj
  have heq : c.flatPrimalCoordinate hc a f.val =ᶠ[𝓝 y]
      FormPullback.pullback e (c.flatPrimalCoordinate hc (A.chart j) f.val) := by
    filter_upwards [e.open_source.mem_nhds he] with z hz
    exact c.flatPrimalCoordinate_transition hc a (A.chart j) ha (A.modelCover.chart_smooth j) _ hz
  rw [c.flatPrimalCoordinate_transition hc a (A.chart j) ha (A.modelCover.chart_smooth j) _ he,
    c.flatPrimalCoordinate_local_d hc A f j hjy,heq.extDeriv_eq,
    FormPullback.pullback_extDeriv e _
      (((c.flatPrimalCoordinate_local_smooth hc A f j).contDiffAt
        ((A.chart j).open_target.mem_nhds hjy)).differentiableAt (by simp))
      ((SmoothChartLocalLp.transition_smooth a (A.chart j) ha (A.modelCover.chart_smooth j)).contDiffAt
        (e.open_source.mem_nhds he))]
  rfl

theorem flatPrimalToOpen_d (a : OpenPartialHomeomorph M E)
    (ha : a ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M) (f : Forms A p) :
    c.flatPrimalToOpen hc A a ha (smoothD A (c.nativePrimalConnection hc A) f)=
      OpenEuclideanForms.d (targetOpen a) (c.flatPrimalToOpen hc A a ha f) := by
  apply OpenEuclideanForms.ext_of_eqOn (targetOpen a)
  intro y hy
  rw [c.flatPrimalToOpen_apply hc A a ha _ hy,OpenEuclideanForms.d_apply_mem (targetOpen a) _ hy]
  have he := OpenEuclideanForms.pack_eventuallyEq (targetOpen a)
    (c.flatPrimalCoordinate hc a f.val) (c.flatPrimalCoordinate_smooth hc A a ha f) hy
  exact (c.flatPrimalCoordinate_d hc A a ha f hy).trans he.extDeriv_eq.symm

theorem flatPrimalOpenEquiv_d (a : OpenPartialHomeomorph M E)
    (ha : a ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M) (hs : a.source=univ) (f : Forms A p) :
    c.flatPrimalOpenEquiv hc A a ha hs (smoothD A (c.nativePrimalConnection hc A) f)=
      OpenEuclideanForms.d (targetOpen a) (c.flatPrimalOpenEquiv hc A a ha hs f) :=
  c.flatPrimalToOpen_d hc A a ha f

theorem flatPrimalOpenEquiv_symm_d (a : OpenPartialHomeomorph M E)
    (ha : a ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M) (hs : a.source=univ)
    (f : OpenEuclideanForms.Space (F := Fin r → ℂ) (targetOpen a) p) :
    (c.flatPrimalOpenEquiv hc A a ha hs).symm (OpenEuclideanForms.d (targetOpen a) f)=
      smoothD A (c.nativePrimalConnection hc A) ((c.flatPrimalOpenEquiv hc A a ha hs).symm f) := by
  apply (c.flatPrimalOpenEquiv hc A a ha hs).injective
  rw [LinearEquiv.apply_symm_apply,c.flatPrimalOpenEquiv_d,LinearEquiv.apply_symm_apply]

end ANNS.CousinData.Cocycle
