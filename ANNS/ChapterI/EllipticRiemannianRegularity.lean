module

public import ANNS.ChapterI.EllipticVolumeUnique
public import ANNS.ChapterI.EllipticMetricIntegral

/-! # Regularity of the canonical density throughout the maximal atlas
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

theorem coordinateDensity_positive (hρ : C.RiemannianFactors ρ) (c : OpenPartialHomeomorph M (Chart n))
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,Fin n → ℝ) ∞ M) {y : Chart n} (hy : y ∈ c.target) :
    0 < coordinateDensity c y := by
  obtain ⟨j,hj⟩ := C.covers (c.symm y)
  let φ := c.symm.trans (C.chart j)
  have h : y ∈ φ.source := ⟨hy,hj⟩
  have he := SmoothChartLocalLp.transition_smooth c (C.chart j) hc (C.chart_smooth j)
  have hi := SmoothChartLocalLp.transition_smooth (C.chart j) c (C.chart_smooth j) hc
  rw [C.riemannian_factor_change ρ hρ c hc j h]
  exact mul_pos (abs_pos.mpr (chart_det_ne φ he hi h)) (ρ.positive j _ (φ.mapsTo h).1)

theorem coordinateDensity_smooth (hs : C.SmoothDensity ρ) (hρ : C.RiemannianFactors ρ) (c : OpenPartialHomeomorph M (Chart n))
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,Fin n → ℝ) ∞ M) :
    ContDiffOn ℝ ∞ (coordinateDensity c) c.target := by
  intro y hy
  obtain ⟨j,hj⟩ := C.covers (c.symm y)
  let φ := c.symm.trans (C.chart j)
  have h : y ∈ φ.source := ⟨hy,hj⟩
  have he := SmoothChartLocalLp.transition_smooth c (C.chart j) hc (C.chart_smooth j)
  have hi := SmoothChartLocalLp.transition_smooth (C.chart j) c (C.chart_smooth j) hc
  have hd := chart_abs_det_smooth φ he hi
  have ht := (hs j).comp he (fun _ hz ↦ (φ.mapsTo hz).1)
  refine (((hd.mul ht).contDiffAt (φ.open_source.mem_nhds h)).congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [φ.open_source.mem_nhds h] with z hz
  exact C.riemannian_factor_change ρ hρ c hc j hz

end ANNS.SmoothBundle.CoordinateCover
