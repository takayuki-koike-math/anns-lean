module

public import ANNS.ChapterI.ManifoldExteriorPullbackSmooth
public import ANNS.ChapterI.ManifoldSmoothExterior
public import ANNS.ChapterI.OpenEuclideanForms

/-! # Reconstructing actual manifold forms from a global smooth chart

The inverse of the coordinate representation uses the actual tangent map.
Both inverse identities follow from the manifold inverse function rule;
smoothness in every adapted chart follows from the proved transition rule.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
open Set Function Filter Topology Bundle
open scoped Manifold ContDiff

namespace ANNS.ChartScalarReconstruction

open ManifoldExteriorDerivative

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {p : ℕ}
    (c : OpenPartialHomeomorph M E)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M)

def targetOpen : TopologicalSpace.Opens E := ⟨c.target,c.open_target⟩

def reconstruct (η : E → E [⋀^Fin p]→L[ℝ] ℂ) : Section (E := E) (M := M) p :=
  fun x ↦ (η (c x)).compContinuousLinearMap (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c x)

include hc in
theorem coordinate_section (η : E → E [⋀^Fin p]→L[ℝ] ℂ)
    {y : E} (hy : y ∈ c.target) : coordinate c (reconstruct c η) y=η y := by
  ext v
  change η (c (c.symm y)) (fun i ↦ mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c (c.symm y)
    (ChartTangentMaps.inverseTangent c y (v i)))=η y v
  rw [c.right_inv hy]
  congr 1
  funext i
  exact congrArg (fun L ↦ L (v i))
    ((ChartTangentMaps.chart_mdifferentiable c hc).comp_symm_deriv hy)

include hc in
theorem section_coordinate (η : Section (E := E) (M := M) p)
    {x : M} (hx : x ∈ c.source) : reconstruct c (coordinate c η) x=η x := by
  ext v
  change η (c.symm (c x)) (fun i ↦ ChartTangentMaps.inverseTangent c (c x)
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c x (v i)))=η x v
  have h := (ChartTangentMaps.chart_mdifferentiable c hc).symm_comp_deriv hx
  rw [c.left_inv hx]
  congr 1
  funext i
  exact congrArg (fun L ↦ L (v i)) h

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

include hc in
theorem coordinate_smooth (f : ManifoldSimplexCurrents.SmoothForms (m := p) A) :
    ContDiffOn ℝ ∞ (coordinate c (ManifoldSimplexCurrents.scalarForm A f)) c.target :=
  pullback_smooth A c.symm _ c.open_target
    (contMDiffOn_symm_of_mem_maximalAtlas hc)
    (ManifoldExteriorDerivative.coordinate_smooth A f)

include hc in
theorem section_smooth (hs : c.source=univ)
    (η : E → E [⋀^Fin p]→L[ℝ] ℂ) (hη : ContDiffOn ℝ ∞ η c.target) (j : A.Index) :
    ContDiffOn ℝ ∞ (coordinate (A.chart j) (reconstruct c η)) (A.chart j).target := by
  let e := (A.chart j).symm.trans c
  have he : e.source=(A.chart j).target := by
    ext y
    simp only [e,OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source,hs,
      preimage_univ,inter_univ]
  have hmaps : MapsTo e e.source c.target := fun y hy ↦ c.map_source hy.2
  have hsm := FormPullback.pullback_smooth e η e.open_source
    (SmoothChartLocalLp.transition_smooth (A.chart j) c (A.modelCover.chart_smooth j) hc)
    hη hmaps
  rw [he] at hsm
  apply hsm.congr
  intro y hy
  have hey : y ∈ e.source := he ▸ hy
  rw [coordinate_transition (A.chart j) c (A.modelCover.chart_smooth j) hc _ hey,
    coordinate_section c hc η (hmaps hey)]
  rfl

def ofOpenForm (hs : c.source=univ)
    (η : OpenEuclideanForms.Space (F := ℂ) (targetOpen c) p) :
    ManifoldSimplexCurrents.SmoothForms (m := p) A :=
  ofScalarSection A (reconstruct c η)
    (section_smooth c hc A hs η (OpenEuclideanForms.smooth (targetOpen c) η))

theorem scalarForm_ofOpenForm (hs : c.source=univ)
    (η : OpenEuclideanForms.Space (F := ℂ) (targetOpen c) p) :
    ManifoldSimplexCurrents.scalarForm A (ofOpenForm c hc A hs η)=reconstruct c η :=
  scalarForm_ofScalarSection A _ _

def toOpenForm (f : ManifoldSimplexCurrents.SmoothForms (m := p) A) :
    OpenEuclideanForms.Space (F := ℂ) (targetOpen c) p :=
  OpenEuclideanForms.pack (targetOpen c) (coordinate c (ManifoldSimplexCurrents.scalarForm A f))
    (coordinate_smooth c hc A f)

theorem toOpenForm_apply (f : ManifoldSimplexCurrents.SmoothForms (m := p) A)
    {y : E} (hy : y ∈ c.target) :
    toOpenForm c hc A f y=coordinate c (ManifoldSimplexCurrents.scalarForm A f) y :=
  OpenEuclideanForms.pack_apply_mem (targetOpen c) _ _ hy

theorem toOpenForm_ofOpenForm (hs : c.source=univ)
    (η : OpenEuclideanForms.Space (F := ℂ) (targetOpen c) p) :
    toOpenForm c hc A (ofOpenForm c hc A hs η)=η := by
  apply OpenEuclideanForms.ext_of_eqOn (targetOpen c)
  intro y hy
  rw [toOpenForm_apply c hc A _ hy,scalarForm_ofOpenForm,coordinate_section c hc η hy]

theorem ofOpenForm_toOpenForm (hs : c.source=univ)
    (f : ManifoldSimplexCurrents.SmoothForms (m := p) A) :
    ofOpenForm c hc A hs (toOpenForm c hc A f)=f := by
  apply scalarForm_injective A
  rw [scalarForm_ofOpenForm]
  funext x
  have hx : x ∈ c.source := hs ▸ mem_univ x
  change (toOpenForm c hc A f (c x)).compContinuousLinearMap
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c x)=_
  rw [toOpenForm_apply c hc A f (c.map_source hx)]
  exact section_coordinate c hc _ hx

end ANNS.ChartScalarReconstruction
