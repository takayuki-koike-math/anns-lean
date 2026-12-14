module

public import ANNS.ChapterI.EllipticMeasureChartPiece
public import ANNS.ChapterI.TangentDensitySmooth

/-! # Riemannian coordinate densities in arbitrary smooth charts
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.SmoothBundle.CoordinateCover
open ANNS.SmoothFields ANNS.SmoothPartials ANNS.EllipticLocal CoordinatePDE

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (P : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source))
    (ρ : C.PositiveChartDensity)

open RiemannianDensity
open scoped Bundle
variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)]

def RiemannianFactors : Prop :=
  ∀ j y,y ∈ (C.chart j).target → ρ.density j y = coordinateDensity (C.chart j) y

theorem coordinateMatrix_det (J : Chart n →L[ℝ] Chart n) :
    (coordinateMatrix J).det = J.det := by
  change _ = LinearMap.det J.toLinearMap
  rw [← LinearMap.det_toMatrix']
  congr 1
  ext i j
  rw [LinearMap.toMatrix'_apply]
  simp only [coordinateMatrix,Pi.basisFun_apply]
  rfl

theorem riemannian_factor_change (hρ : C.RiemannianFactors ρ) (c : OpenPartialHomeomorph M (Chart n))
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,Fin n → ℝ) ∞ M)
    (j : C.Index) {y : Chart n} (hy : y ∈ (c.symm.trans (C.chart j)).source) :
    coordinateDensity c y = |(fderiv ℝ (c.symm.trans (C.chart j)) y).det| *
      ρ.density j (c.symm.trans (C.chart j) y) := by
  rw [coordinateDensity_transition _ _ hc (C.chart_smooth j) hy,coordinateMatrix_det,
    hρ j _ ((c.symm.trans (C.chart j)).mapsTo hy).1]

theorem coordinateDensity_regular (hρ : C.RiemannianFactors ρ) (c : OpenPartialHomeomorph M (Chart n))
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,Fin n → ℝ) ∞ M) :
    ContinuousOn (coordinateDensity c) c.target := by
  intro y hy
  obtain ⟨j,hj⟩ := C.covers (c.symm y)
  let φ := c.symm.trans (C.chart j)
  have h : y ∈ φ.source := ⟨hy,hj⟩
  have he := SmoothChartLocalLp.transition_smooth c (C.chart j) hc (C.chart_smooth j)
  have hi := SmoothChartLocalLp.transition_smooth (C.chart j) c (C.chart_smooth j) hc
  have hd := (chart_abs_det_smooth φ he hi).continuousOn
  have ht := (ρ.continuous j).comp he.continuousOn (fun _ hz ↦ (φ.mapsTo hz).1)
  refine (((hd.mul ht).continuousAt (φ.open_source.mem_nhds h)).congr ?_).continuousWithinAt
  filter_upwards [φ.open_source.mem_nhds h] with z hz
  exact (C.riemannian_factor_change ρ hρ c hc j hz).symm

end ANNS.SmoothBundle.CoordinateCover
