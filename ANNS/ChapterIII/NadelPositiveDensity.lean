module

public import ANNS.ChapterIII.NadelMass

/-! # ANNS III.2.134. Removing a positive continuous volume factor in a neighborhood -/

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
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} {φ ψ : X → EReal} {f g : X → ℂ} {x : X} {U V : Opens X}

theorem Near.unrestrict {s : Set X} (h : Near (μ.restrict s) φ f x) (hs : s ∈ 𝓝 x) :
    Near μ φ f x := by
  obtain ⟨U,hx,hU⟩ := h
  rw [Measure.restrict_restrict U.isOpen.measurableSet] at hU
  exact near_iff.mpr ⟨_,inter_mem (U.isOpen.mem_nhds hx) hs,hU⟩

omit [BorelSpace X] in
theorem Near.mono_measure {ν : Measure X} (h : Near μ φ f x) (he : ν ≤ μ) :
    Near ν φ f x := by
  obtain ⟨W,hx,hW⟩ := h
  exact ⟨W,hx,lt_of_le_of_lt (lintegral_mono' (Measure.restrict_mono Set.Subset.rfl he)
    le_rfl) hW⟩

theorem Near.of_positive_density {r : X → ℝ}
    (h : Near (μ.withDensity (fun y ↦ ENNReal.ofReal (r y))) φ f x)
    (hc : ContinuousAt r x) (hp : 0 < r x) : Near μ φ f x := by
  obtain ⟨W,hx,hW⟩ := h
  obtain ⟨s,hs,ho,hy⟩ := mem_nhds_iff.mp
    ((hc.eventually (lt_mem_nhds (half_lt_self hp))).and (W.isOpen.mem_nhds hx))
  have he : ENNReal.ofReal (r x / 2) • μ.restrict s ≤
      (μ.withDensity (fun y ↦ ENNReal.ofReal (r y))).restrict (W : Set X) := by
    refine le_trans ?_ (Measure.restrict_mono (show s ⊆ W from fun _ hz ↦ (hs hz).2) le_rfl)
    rw [← withDensity_const,restrict_withDensity ho.measurableSet]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem ho.measurableSet] with z hz
    exact ENNReal.ofReal_le_ofReal (hs hz).1.le
  have hl := lt_of_le_of_lt (lintegral_mono' he le_rfl) hW
  rw [lintegral_smul_measure,smul_eq_mul] at hl
  refine near_iff.mpr ⟨s,ho.mem_nhds hy,lt_top_iff_ne_top.mpr fun ht ↦ ?_⟩
  rw [ht,ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr (half_pos hp)))] at hl
  exact lt_irrefl _ hl

end Multiplier

end ANNS.ChapterIII.ComplexGeometry
