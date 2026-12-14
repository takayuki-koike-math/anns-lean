module

public import ANNS.ChapterI.EllipticRiemannianFactors

/-! # The partition volume in any smooth chart

Change variables on the overlap only. The square weights extend the equality by zero, then sum to one.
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

variable [MeasurableSpace M] [BorelSpace M]

theorem riemannian_piece (hρ : C.RiemannianFactors ρ) (c : OpenPartialHomeomorph M (Chart n))
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,Fin n → ℝ) ∞ M)
    {s : Set M} (hs : MeasurableSet s) (hs' : s ⊆ c.source) (i : P.Index) :
    (C.localVolume P ρ i).map (C.chart (P.chart i)).symm s =
      ∫⁻ y in inChart c s,ENNReal.ofReal (coordinateDensity c y * P.weight i (c.symm y) ^ 2) := by
  let d := C.chart (P.chart i)
  let φ := c.symm.trans d
  let S := inChart c s ∩ φ.source
  have hm : MeasurableSet S := (inChart_measurable c hs).inter φ.open_source.measurableSet
  have he := SmoothChartLocalLp.transition_smooth c d hc (C.chart_smooth (P.chart i))
  have hd : ∀ x ∈ S,HasFDerivWithinAt φ (fderiv ℝ φ x) S x := fun x hx ↦
    ((he.contDiffAt (φ.open_source.mem_nhds hx.2)).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  have hz (y) (hy : y ∈ inChart c s) (h : y ∉ φ.source) :
      coordinateDensity c y * P.weight i (c.symm y) ^ 2 = 0 := by
    have ht : c.symm y ∉ tsupport (P.weight i) := fun ht ↦ h ⟨hy.2,P.subordinate i ht⟩
    simp [image_eq_zero_of_notMem_tsupport ht]
  rw [C.partition_piece P ρ i hs,← overlap_inChart (d := d) hs',
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hm hd (φ.injOn.mono inter_subset_right),
    ← restrict_lintegral _ (inChart_measurable c hs) φ.open_source.measurableSet hz]
  apply setLIntegral_congr_fun hm
  intro y hy
  dsimp only
  rw [← ENNReal.ofReal_mul (abs_nonneg _),volumeFactor,
    C.riemannian_factor_change ρ hρ c hc (P.chart i) hy.2,mul_assoc]
  have hv : d.symm (φ y) = c.symm y := d.left_inv hy.2.2
  simp only [d,φ] at hv ⊢
  rw [hv]

/-- Formula on every Borel subset of the chart, with no partition remaining. -/
theorem partitionVolume_chart (hρ : C.RiemannianFactors ρ) (c : OpenPartialHomeomorph M (Chart n))
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,Fin n → ℝ) ∞ M)
    {s : Set M} (hs : MeasurableSet s) (hs' : s ⊆ c.source) :
    C.partitionVolume P ρ s =
      ∫⁻ y in inChart c s,ENNReal.ofReal (coordinateDensity c y) := by
  have hm := inChart_measurable c hs
  have hv (i : P.Index) : AEMeasurable
      (fun y ↦ ENNReal.ofReal (coordinateDensity c y * P.weight i (c.symm y) ^ 2))
      (volume.restrict (inChart c s)) :=
    ((((C.coordinateDensity_regular ρ hρ c hc).mul (((P.weight i).property.continuous.comp_continuousOn
      c.continuousOn_symm).pow 2)).mono inter_subset_right).aemeasurable hm).ennreal_ofReal
  rw [partitionVolume,sum_apply]
  simp_rw [C.riemannian_piece P ρ hρ c hc hs hs']
  rw [← lintegral_finsetSum' _ (fun i _ ↦ hv i)]
  apply setLIntegral_congr_fun hm
  intro y _
  dsimp only
  have h₀ : 0 ≤ coordinateDensity c y := Real.sqrt_nonneg _
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ mul_nonneg h₀ (sq_nonneg _)),← Finset.mul_sum,
    P.sum_sq,mul_one]

end ANNS.SmoothBundle.CoordinateCover
