module

public import ANNS.ChapterI.EllipticChartIntegral
public import ANNS.ChapterI.EllipticGlobalVolume

/-! # The Riemannian volume is locally finite and gives positive mass to every nonempty open set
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

variable {μ : Measure M} (hμ : IsRiemannianVolume n μ)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,Fin n → ℝ) ∞ M)
variable [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] [SigmaCompactSpace M]
    [IsContinuousRiemannianBundle (Fin n → ℝ) (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)]

open IsManifold

include hμ in
theorem IsRiemannianVolume.locallyFinite : IsLocallyFiniteMeasure μ := by
  constructor
  intro x
  let a := chartAt (Chart n) x
  have ha : a ∈ maximalAtlas 𝓘(ℝ,Fin n → ℝ) ∞ M := chart_mem_maximalAtlas x
  have hx : x ∈ a.source := mem_chart_source _ _
  obtain ⟨ε,hε,hε'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (a.open_target.mem_nhds (a.map_source hx))
  let V := a.source ∩ a ⁻¹' Metric.ball (a x) ε
  have hv := a.isOpen_inter_preimage (Metric.isOpen_ball (x := a x) (ε := ε))
  refine ⟨V,hv.mem_nhds ⟨hx,Metric.mem_ball_self hε⟩,?_⟩
  rw [hμ a ha V hv.measurableSet inter_subset_left]
  have hs : inChart a V ⊆ Metric.closedBall (a x) ε := by
    intro y hy
    have h : a (a.symm y) ∈ Metric.ball (a x) ε := hy.1.2
    rw [a.right_inv hy.2] at h
    exact Metric.ball_subset_closedBall h
  have hi : IntegrableOn (coordinateDensity a) (Metric.closedBall (a x) ε) :=
    ((canonicalDensity_data _ ha).1.mono hε').integrableOn_compact (isCompact_closedBall _ _)
  refine lt_of_le_of_lt (lintegral_mono ?_) (hi.mono_set hs).hasFiniteIntegral
  intro y
  dsimp only
  rw [Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (le_abs_self _)

include hμ in
theorem IsRiemannianVolume.openPos : μ.IsOpenPosMeasure := by
  constructor
  rintro U hU ⟨x,hx⟩
  let a := chartAt (Chart n) x
  have ha : a ∈ maximalAtlas 𝓘(ℝ,Fin n → ℝ) ∞ M := chart_mem_maximalAtlas x
  have hx' : x ∈ a.source := mem_chart_source _ _
  let V := U ∩ a.source
  have hv := hU.inter a.open_source
  have ho : IsOpen (inChart a V) := by
    rw [inChart,inter_comm]
    exact a.isOpen_inter_preimage_symm hv
  have hn : (inChart a V).Nonempty :=
    ⟨a x,by rw [mem_preimage,a.left_inv hx']; exact ⟨hx,hx'⟩,a.map_source hx'⟩
  apply ne_of_gt
  refine lt_of_lt_of_le ?_ (measure_mono (show V ⊆ U from inter_subset_left))
  rw [hμ a ha V hv.measurableSet inter_subset_right]
  have hc' := canonicalDensity_data a ha
  have hme := ((hc'.1.mono (show inChart a V ⊆ a.target from inter_subset_right)).aemeasurable
    (μ := volume) ho.measurableSet).ennreal_ofReal
  by_contra! hz
  have he := (lintegral_eq_zero_iff' hme).mp (nonpos_iff_eq_zero.mp hz)
  have hvp := ho.measure_pos volume hn
  have : NeZero (volume.restrict (inChart a V)) :=
    ⟨fun h ↦ hvp.ne' (by rw [← Measure.restrict_apply_univ,h]; rfl)⟩
  obtain ⟨y,hy,he'⟩ := ((ae_restrict_mem (μ := volume) ho.measurableSet).and he).exists
  exact (ENNReal.ofReal_pos.mpr (hc'.2 y hy.2)).ne' he'

end ANNS.SmoothBundle.CoordinateCover
