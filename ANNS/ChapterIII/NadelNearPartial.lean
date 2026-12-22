module

public import ANNS.ChapterIII.NadelPositiveDensity
public import ANNS.ChapterIII.HermitianChartMeasure

/-! # ANNS III.2.134. Local weighted integrability in both directions under partial coordinate maps -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set MeasureTheory
open WeightedIntegral
open scoped Topology Classical ENNReal

namespace Multiplier


variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {φ : X → EReal} {f : X → ℂ} {x : X} {μ : Measure X}

omit [BorelSpace X] in
theorem Near.map_partial (h : Near μ φ f x) (e : OpenPartialHomeomorph X Y)
    (hx : x ∈ e.source) (hs : ∀ᵐ y ∂μ,y ∈ e.source) (hm : AEMeasurable e μ) :
    Near (μ.map e) (φ ∘ e.symm) (f ∘ e.symm) (e x) := by
  obtain ⟨W,hw,hi⟩ := h
  let V : Opens Y := ⟨e.target ∩ e.symm ⁻¹' (W : Set X),e.symm.isOpen_inter_preimage W.isOpen⟩
  refine ⟨V,⟨e.map_source hx,show e.symm (e x) ∈ W from (e.left_inv hx).symm ▸ hw⟩,?_⟩
  rw [Measure.restrict_map_of_aemeasurable hm V.isOpen.measurableSet]
  refine lt_of_le_of_lt (lintegral_map_le _ hm.restrict) ?_
  have hl : μ.restrict (e ⁻¹' (V : Set Y)) ≤ μ.restrict (W : Set X) := by
    apply Measure.restrict_mono_ae
    filter_upwards [hs] with y hy hy'
    exact (e.left_inv hy) ▸ (show e.symm (e y) ∈ W from hy'.2)
  refine lt_of_le_of_lt (lintegral_mono' hl le_rfl) ?_
  refine lt_of_eq_of_lt (lintegral_congr_ae ?_) hi
  filter_upwards [ae_restrict_of_ae hs] with y hy
  simp only [density,Function.comp_apply,e.left_inv hy]

theorem Near.to_chart (h : Near μ φ f x) (e : OpenPartialHomeomorph X Y) (hx : x ∈ e.source) :
    Near ((μ.restrict e.source).map e) (φ ∘ e.symm) (f ∘ e.symm) (e x) :=
  (h.mono_measure (Measure.restrict_le_self)).map_partial e hx
    (ae_restrict_mem e.open_source.measurableSet)
    (e.continuousOn.aemeasurable e.open_source.measurableSet)

theorem Near.local_density {r : X → ℝ} (h : Near μ φ f x) (hc : ContinuousAt r x) :
    Near (μ.withDensity (fun y ↦ ENNReal.ofReal (r y))) φ f x := by
  obtain ⟨U,hx,hU⟩ := h
  obtain ⟨s,hs,ho,hu⟩ := _root_.mem_nhds_iff.mp
    ((hc.eventually (gt_mem_nhds (lt_add_one _))).and (U.isOpen.mem_nhds hx))
  refine near_iff.mpr ⟨s,ho.mem_nhds hu,?_⟩
  have he : (μ.withDensity (fun y ↦ ENNReal.ofReal (r y))).restrict s ≤
      ENNReal.ofReal (r x + 1) • μ.restrict s := by
    rw [← withDensity_const,restrict_withDensity ho.measurableSet]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem ho.measurableSet] with y hy
    exact ENNReal.ofReal_le_ofReal (hs hy).1.le
  apply lt_of_le_of_lt (lintegral_mono' he le_rfl)
  rw [lintegral_smul_measure,smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_of_le_of_lt
    (lintegral_mono_set (show s ⊆ U from fun _ hz ↦ (hs hz).2)) hU)

end Multiplier

end ANNS.ChapterIII.ComplexGeometry
