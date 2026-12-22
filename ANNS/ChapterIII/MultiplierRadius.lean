module

public import ANNS.ChapterIII.MultiplierSheaf
public import ANNS.ChapterIII.WeightedSeries

/-! # ANNS III.2.133. From sufficiently small balls to an exact test on germs -/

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

open Metric Hardy
open scoped ENat
variable {X : Type} [MetricSpace X] [MeasurableSpace X] {x : X} {μ : Measure X}
    {φ : X → EReal} {f : X → ℂ}

theorem near_ball :
    Near μ φ f x ↔ ∀ᶠ r in 𝓝[>] (0 : ℝ), (∫⁻ y in ball x r, density f φ y ∂μ) < ⊤ := by
  rw [near_iff]
  constructor
  · rintro ⟨W,hW,h⟩
    obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp hW
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
    exact lt_of_le_of_lt (lintegral_mono_set ((ball_subset_ball hr.2.le).trans hb)) h
  · intro h
    obtain ⟨r,hi,hr⟩ := (h.and self_mem_nhdsWithin).exists
    exact ⟨_,ball_mem_nhds x hr,hi⟩

theorem of_small {P : Prop}
    (h : ∀ᶠ r in 𝓝[>] (0 : ℝ), (∫⁻ y in ball x r, density f φ y ∂μ) < ⊤ ↔ P) :
    Near μ φ f x ↔ P := by
  rw [near_ball]
  constructor
  · intro he
    obtain ⟨r,hr,hi⟩ := (h.and he).exists
    exact hr.mp hi
  · exact fun hp ↦ h.mono fun _ he ↦ he.mpr hp

end Multiplier

end ANNS.ChapterIII.ComplexGeometry
