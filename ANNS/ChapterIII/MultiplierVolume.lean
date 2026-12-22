module

public import ANNS.ChapterIII.MultiplierSheaf
public import ANNS.ChapterIII.HermitianMeasureChange

/-! # ANNS III.2.133. Independence of the smooth positive volume form -/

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

theorem Near.with_density {ρ : X → ℝ} (h : Near μ φ f x)
    (hm : Measurable ρ) (hc : ContinuousAt ρ x) :
    Near (μ.withDensity (fun y ↦ ENNReal.ofReal (ρ y))) φ f x := by
  obtain ⟨U,hx,hU⟩ := h
  obtain ⟨s,hs,ho,hu⟩ := mem_nhds_iff.mp
    ((hc.eventually (gt_mem_nhds (lt_add_one _))).and (U.isOpen.mem_nhds hx))
  refine ⟨⟨s,ho⟩,hu,?_⟩
  change (∫⁻ y in s, density f φ y ∂μ.withDensity (fun y ↦ ENNReal.ofReal (ρ y))) < ⊤
  rw [restrict_withDensity ho.measurableSet,lintegral_withDensity_eq_lintegral_mul_non_measurable
    _ hm.ennreal_ofReal (Eventually.of_forall (fun _ ↦ ENNReal.ofReal_lt_top))]
  refine finite_domination (C := ρ x + 1)
    (lt_of_le_of_lt (lintegral_mono_set (show s ⊆ U from fun _ hz ↦ (hs hz).2)) hU) ?_
  filter_upwards [ae_restrict_mem ho.measurableSet] with y hy
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hs hy).1.le) _

open HodgeVolume
variable {A : Atlas X} {n : ℕ} {b : A.Pure n} [SigmaCompactSpace X]
  (G H : Fundamental.Metric b)

theorem change_volume_iff :
    Near (dV G) φ f x ↔ Near (dV H) φ f x := by
  constructor
  · intro h
    rw [change_volume G H]
    exact h.with_density (ratio_continuous G H).measurable (ratio_continuous G H).continuousAt
  · intro h
    rw [change_volume H G]
    exact h.with_density (ratio_continuous H G).measurable (ratio_continuous H G).continuousAt

theorem independent (hG : Admissible (dV G) φ) (hH : Admissible (dV H) φ) :
    ideal A hG = ideal A hH := by
  apply DefiningIdeal.ext_open
  intro U
  apply Ideal.ext
  intro s
  exact forall_congr' fun _ ↦ forall_congr' fun _ ↦ change_volume_iff G H

end Multiplier

end ANNS.ChapterIII.ComplexGeometry
