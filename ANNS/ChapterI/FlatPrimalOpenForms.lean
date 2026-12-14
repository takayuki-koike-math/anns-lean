module

public import ANNS.ChapterI.FlatPrimalGaugeCoordinates

/-! # Smooth full-chart equivalence for genuine flat-bundle forms

Both maps are constructed on the actual native form space. Local constancy
of the proved flat gauge and smooth coordinate transitions prove smoothness
of the reconstruction and of the forward map on any maximal-atlas chart.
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
    (a : OpenPartialHomeomorph M E) (ha : a ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M)
    {p : ℕ}

include ha in
theorem flatPrimalCoordinate_smooth (f : Forms A p) :
    ContDiffOn ℝ ∞ (c.flatPrimalCoordinate hc a f.val) a.target := by
  intro y hy
  obtain ⟨j,hj⟩ := A.modelCover.covers (a.symm y)
  let e := a.symm.trans (A.chart j)
  have he : y ∈ e.source := ⟨hy,hj⟩
  have hmaps : MapsTo e e.source (A.chart j).target := fun _ hz ↦ (A.chart j).map_source hz.2
  have hsm := FormPullback.pullback_smooth e
    (c.flatPrimalCoordinate hc (A.chart j) f.val) e.open_source
    (SmoothChartLocalLp.transition_smooth a (A.chart j) ha (A.modelCover.chart_smooth j))
    (c.flatPrimalCoordinate_local_smooth hc A f j) hmaps
  have heq : c.flatPrimalCoordinate hc a f.val =ᶠ[𝓝 y]
      FormPullback.pullback e (c.flatPrimalCoordinate hc (A.chart j) f.val) := by
    filter_upwards [e.open_source.mem_nhds he] with z hz
    exact c.flatPrimalCoordinate_transition hc a (A.chart j) ha (A.modelCover.chart_smooth j) _ hz
  exact ((hsm.contDiffAt (e.open_source.mem_nhds he)).congr_of_eventuallyEq heq).contDiffWithinAt

include ha in
theorem flatPrimalReconstruct_smooth (hs : a.source=univ)
    (θ : E → E [⋀^Fin p]→L[ℝ] (Fin r → ℂ))
    (hθ : ContDiffOn ℝ ∞ θ a.target) (j : A.Index) :
    ContDiffOn ℝ ∞ (coordinate A (c.flatPrimalReconstruct hc a θ) j) (A.chart j).target := by
  let e := (A.chart j).symm.trans a
  have he : e.source=(A.chart j).target := by
    ext y
    simp only [e,OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source,hs,
      preimage_univ,inter_univ]
  have hmaps : MapsTo e e.source a.target := fun _ hy ↦ a.map_source hy.2
  have hsm := FormPullback.pullback_smooth e θ e.open_source
    (SmoothChartLocalLp.transition_smooth (A.chart j) a (A.modelCover.chart_smooth j) ha) hθ hmaps
  intro y hy
  let L := (ConnectionForms.coefficientAction E (Fin r → ℂ) p
    (actionCLE (F := Fin r → ℂ) (c.flatGaugeChart hc A j y)⁻¹).toContinuousLinearMap).restrictScalars ℝ
  have heq : coordinate A (c.flatPrimalReconstruct hc a θ) j =ᶠ[𝓝 y]
      (fun z ↦ L (FormPullback.pullback e θ z)) := by
    filter_upwards [(A.chart j).open_target.mem_nhds hy,c.flatGaugeChart_eventually hc A j hy] with z hz hg
    rw [c.primalCoordinate_eq_flatPrimalCoordinate hc A _ j hz,hg,
      c.flatPrimalCoordinate_transition hc (A.chart j) a (A.modelCover.chart_smooth j) ha _ (he ▸ hz),
      c.flatPrimalCoordinate_reconstruct hc a ha θ (hmaps (he ▸ hz))]
    rfl
  exact ((L.contDiff.contDiffAt.comp y (hsm.contDiffAt (e.open_source.mem_nhds (he ▸ hy)))).congr_of_eventuallyEq heq).contDiffWithinAt

def flatPrimalToOpen (f : Forms A p) : OpenEuclideanForms.Space (F := Fin r → ℂ) (targetOpen a) p :=
  OpenEuclideanForms.pack (targetOpen a) (c.flatPrimalCoordinate hc a f.val)
    (c.flatPrimalCoordinate_smooth hc A a ha f)

theorem flatPrimalToOpen_apply (f : Forms A p) {y : E} (hy : y ∈ a.target) :
    c.flatPrimalToOpen hc A a ha f y=c.flatPrimalCoordinate hc a f.val y :=
  OpenEuclideanForms.pack_apply_mem (targetOpen a) _ _ hy

def flatPrimalFromOpen (hs : a.source=univ)
    (θ : OpenEuclideanForms.Space (F := Fin r → ℂ) (targetOpen a) p) : Forms A p :=
  ⟨c.flatPrimalReconstruct hc a θ,
    c.flatPrimalReconstruct_smooth hc A a ha hs θ (OpenEuclideanForms.smooth (targetOpen a) θ)⟩

theorem flatPrimalFromOpen_glue (hs : a.source=univ)
    (θ : OpenEuclideanForms.Space (F := Fin r → ℂ) (targetOpen a) p) :
    (c.flatPrimalFromOpen hc A a ha hs θ).val=c.flatPrimalReconstruct hc a θ :=
  rfl

theorem flatPrimalToOpen_fromOpen (hs : a.source=univ)
    (θ : OpenEuclideanForms.Space (F := Fin r → ℂ) (targetOpen a) p) :
    c.flatPrimalToOpen hc A a ha (c.flatPrimalFromOpen hc A a ha hs θ)=θ := by
  apply OpenEuclideanForms.ext_of_eqOn (targetOpen a)
  intro y hy
  rw [c.flatPrimalToOpen_apply hc A a ha _ hy,c.flatPrimalFromOpen_glue,
    c.flatPrimalCoordinate_reconstruct hc a ha θ hy]

theorem flatPrimalFromOpen_toOpen (hs : a.source=univ) (f : Forms A p) :
    c.flatPrimalFromOpen hc A a ha hs (c.flatPrimalToOpen hc A a ha f)=f := by
  apply Subtype.ext
  rw [c.flatPrimalFromOpen_glue]
  funext x
  have hx : x ∈ a.source := hs ▸ mem_univ x
  change c.nativePrimalForm hc (fun z ↦ (c.flatPrimalToOpen hc A a ha f (a z)).compContinuousLinearMap
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) a z)) x=_
  change (((c.nativeFlatEquiv hc x).symm.toContinuousLinearMap).restrictScalars ℝ).compContinuousAlternatingMap
    ((c.flatPrimalToOpen hc A a ha f (a x)).compContinuousLinearMap (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) a x))=_
  rw [c.flatPrimalToOpen_apply hc A a ha f (a.map_source hx)]
  exact c.flatPrimalReconstruct_coordinate hc a ha _ hx

end ANNS.CousinData.Cocycle
