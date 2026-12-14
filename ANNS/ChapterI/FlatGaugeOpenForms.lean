module

public import ANNS.ChapterI.FlatGaugeCoordinates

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
open ChartScalarReconstruction BundleConnection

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

local instance instFlatGaugeOpenModelGroup (p : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance instFlatGaugeOpenModelComplex (p : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance instFlatGaugeOpenModelReal (p : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance instFlatGaugeOpenFiberGroup (p : ℕ) : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) (c.NativeFiber (F := Fin r → ℂ) hc) (Fin p) x) := fun _ ↦ inferInstance

include ha in
theorem flatCoordinate_smooth (f : Forms A p) :
    ContDiffOn ℝ ∞ (c.flatCoordinate hc a ((A.formCover (Fin p)).glue f)) a.target := by
  intro y hy
  obtain ⟨j,hj⟩ := A.modelCover.covers (a.symm y)
  let e := a.symm.trans (A.chart j)
  have he : y ∈ e.source := ⟨hy,hj⟩
  have hmaps : MapsTo e e.source (A.chart j).target := fun _ hz ↦ (A.chart j).map_source hz.2
  have hsm := FormPullback.pullback_smooth e
    (c.flatCoordinate hc (A.chart j) ((A.formCover (Fin p)).glue f)) e.open_source
    (SmoothChartLocalLp.transition_smooth a (A.chart j) ha (A.modelCover.chart_smooth j))
    (c.flatCoordinate_local_smooth hc A f j) hmaps
  have heq : c.flatCoordinate hc a ((A.formCover (Fin p)).glue f) =ᶠ[𝓝 y]
      FormPullback.pullback e (c.flatCoordinate hc (A.chart j) ((A.formCover (Fin p)).glue f)) := by
    filter_upwards [e.open_source.mem_nhds he] with z hz
    exact c.flatCoordinate_transition hc a (A.chart j) ha (A.modelCover.chart_smooth j) _ hz
  exact ((hsm.contDiffAt (e.open_source.mem_nhds he)).congr_of_eventuallyEq heq).contDiffWithinAt

include ha in
theorem flatReconstruct_smooth (hs : a.source=univ)
    (θ : E → E [⋀^Fin p]→L[ℝ] ((Fin r → ℂ) →L[ℂ] ℂ))
    (hθ : ContDiffOn ℝ ∞ θ a.target) (j : A.Index) :
    ContDiffOn ℝ ∞ (coordinate A (c.flatReconstruct hc a θ) j) (A.chart j).target := by
  let e := (A.chart j).symm.trans a
  have he : e.source=(A.chart j).target := by
    ext y
    simp only [e,OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source,hs,
      preimage_univ,inter_univ]
  have hmaps : MapsTo e e.source a.target := fun _ hy ↦ a.map_source hy.2
  have hsm := FormPullback.pullback_smooth e θ e.open_source
    (SmoothChartLocalLp.transition_smooth (A.chart j) a (A.modelCover.chart_smooth j) ha) hθ hmaps
  intro y hy
  let L := (ConnectionForms.coefficientAction E ((Fin r → ℂ) →L[ℂ] ℂ) p
    (dualActionCLE (F := Fin r → ℂ) (c.flatGaugeChart hc A j y)).toContinuousLinearMap).restrictScalars ℝ
  have heq : coordinate A (c.flatReconstruct hc a θ) j =ᶠ[𝓝 y]
      (fun z ↦ L (FormPullback.pullback e θ z)) := by
    filter_upwards [(A.chart j).open_target.mem_nhds hy,c.flatGaugeChart_eventually hc A j hy] with z hz hg
    rw [c.coordinate_eq_flatCoordinate hc A _ j hz,hg,
      c.flatCoordinate_transition hc (A.chart j) a (A.modelCover.chart_smooth j) ha _ (he ▸ hz),
      c.flatCoordinate_reconstruct hc a ha θ (hmaps (he ▸ hz))]
    rfl
  exact ((L.contDiff.contDiffAt.comp y (hsm.contDiffAt (e.open_source.mem_nhds (he ▸ hy)))).congr_of_eventuallyEq heq).contDiffWithinAt

def flatToOpen (f : Forms A p) : OpenEuclideanForms.Space (F := (Fin r → ℂ) →L[ℂ] ℂ) (targetOpen a) p :=
  OpenEuclideanForms.pack (targetOpen a) (c.flatCoordinate hc a ((A.formCover (Fin p)).glue f))
    (c.flatCoordinate_smooth hc A a ha f)

theorem flatToOpen_apply (f : Forms A p) {y : E} (hy : y ∈ a.target) :
    c.flatToOpen hc A a ha f y=c.flatCoordinate hc a ((A.formCover (Fin p)).glue f) y :=
  OpenEuclideanForms.pack_apply_mem (targetOpen a) _ _ hy

def flatFromOpen (hs : a.source=univ)
    (θ : OpenEuclideanForms.Space (F := (Fin r → ℂ) →L[ℂ] ℂ) (targetOpen a) p) : Forms A p :=
  ofSection A (c.flatReconstruct hc a θ)
    (c.flatReconstruct_smooth hc A a ha hs θ (OpenEuclideanForms.smooth (targetOpen a) θ))

theorem flatFromOpen_glue (hs : a.source=univ)
    (θ : OpenEuclideanForms.Space (F := (Fin r → ℂ) →L[ℂ] ℂ) (targetOpen a) p) :
    (A.formCover (Fin p)).glue (c.flatFromOpen hc A a ha hs θ)=c.flatReconstruct hc a θ :=
  glue_ofSection A _ _

theorem flatToOpen_fromOpen (hs : a.source=univ)
    (θ : OpenEuclideanForms.Space (F := (Fin r → ℂ) →L[ℂ] ℂ) (targetOpen a) p) :
    c.flatToOpen hc A a ha (c.flatFromOpen hc A a ha hs θ)=θ := by
  apply OpenEuclideanForms.ext_of_eqOn (targetOpen a)
  intro y hy
  rw [c.flatToOpen_apply hc A a ha _ hy,c.flatFromOpen_glue,
    c.flatCoordinate_reconstruct hc a ha θ hy]

theorem flatFromOpen_toOpen (hs : a.source=univ) (f : Forms A p) :
    c.flatFromOpen hc A a ha hs (c.flatToOpen hc A a ha f)=f := by
  apply (A.formCover (Fin p)).glue_injective
  rw [c.flatFromOpen_glue]
  funext x
  have hx : x ∈ a.source := hs ▸ mem_univ x
  change c.nativeForm hc (fun z ↦ (c.flatToOpen hc A a ha f (a z)).compContinuousLinearMap
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) a z)) x=_
  change (((c.nativeFlatDual hc x).symm.toContinuousLinearMap).restrictScalars ℝ).compContinuousAlternatingMap
    ((c.flatToOpen hc A a ha f (a x)).compContinuousLinearMap (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) a x))=_
  rw [c.flatToOpen_apply hc A a ha f (a.map_source hx)]
  exact c.flatReconstruct_coordinate hc a ha _ hx

end ANNS.CousinData.Cocycle
