module

public import ANNS.ChapterI.EllipticVolumeUnique
public import ANNS.ChapterI.EllipticCanonicalVolume

/-! # Riemannian volume on a chart, with no global compactness hypothesis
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

open RiemannianDensity
open scoped Bundle
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)]
    [MeasurableSpace M] [BorelSpace M]
    {s : Set M} {c d : OpenPartialHomeomorph M (Chart n)}


def chartWeight (c : OpenPartialHomeomorph M (Chart n)) : Measure (Chart n) :=
  (volume.restrict c.target).withDensity (fun y ↦ ENNReal.ofReal (coordinateDensity c y))

def chartVolume (c : OpenPartialHomeomorph M (Chart n)) : Measure M :=
  (chartWeight c).map c.symm

theorem chartWeight_measurable : AEMeasurable c.symm (chartWeight c) :=
  (c.continuousOn_symm.aemeasurable c.open_target.measurableSet).mono_ac
    (withDensity_absolutelyContinuous _ _)

theorem chartVolume_apply (hs : MeasurableSet s) :
    chartVolume c s = ∫⁻ y in inChart c s, ENNReal.ofReal (coordinateDensity c y) := by
  rw [chartVolume,Measure.map_apply_of_aemeasurable chartWeight_measurable hs,chartWeight,
    withDensity_apply',Measure.restrict_restrict' c.open_target.measurableSet]
  rfl

theorem chartVolume_change
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,Fin n → ℝ) ∞ M)
    (hd : d ∈ IsManifold.maximalAtlas 𝓘(ℝ,Fin n → ℝ) ∞ M)
    (hs : MeasurableSet s) (hsc : s ⊆ c.source) (hsd : s ⊆ d.source) :
    chartVolume c s = chartVolume d s := by
  let φ := c.symm.trans d
  have hm := inChart_measurable c hs
  have ht : inChart c s ⊆ φ.source := fun _ hy ↦ ⟨hy.2,hsd hy.1⟩
  have he := SmoothChartLocalLp.transition_smooth c d hc hd
  have hf : ∀ x ∈ inChart c s,HasFDerivWithinAt φ (fderiv ℝ φ x) (inChart c s) x := fun x hx ↦
    ((he.contDiffAt (φ.open_source.mem_nhds (ht hx))).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt
  rw [chartVolume_apply hs,chartVolume_apply hs,← overlap_inChart (d := d) hsc,
    inter_eq_self_of_subset_left ht,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hm hf (φ.injOn.mono ht)]
  apply setLIntegral_congr_fun hm
  intro y hy
  dsimp only
  rw [← ENNReal.ofReal_mul (abs_nonneg _),coordinateDensity_transition _ _ hc hd (ht hy),
    coordinateMatrix_det]

end ANNS.SmoothBundle.CoordinateCover
