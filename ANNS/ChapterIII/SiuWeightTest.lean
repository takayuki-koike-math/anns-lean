module

public import ANNS.ChapterIII.SiuPowerComparison

/-! # ANNS III.2.103. The two uniform comparisons give genuine local integrability and divergence. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2370000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.SiuLevels

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 5000
open Set Function Filter Topology
open scoped ContDiff Topology Classical
open ANNS.ChapterIII ANNS.OneVariable ANNS.ChapterIII.Plurisubharmonic LelongNumber
open ANNS.ChapterIII.MetricRegularization
open Real InnerProductSpace MeasureTheory Metric

variable {b c r R M : ℝ}
open ComplexTangent ComplexGeometry ComplexGeometry.Slice
open scoped ENNReal
variable {n k : ℕ} {U : Set (H n)} {x y z : H n} {v : H (n+k)}
    {u : H n → WithBot ℝ} {d t : ℝ}
open WeightedIntegral ComplexGeometry.Multiplier
variable {a B : ℝ}

/-- The upper logarithmic bound at the center gives divergence at equality. -/
theorem test_diverges [NeZero n] (ha : 0 < a) (hc : (n:ℝ) ≤ a*c)
    (h : ∃ B δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r ≤ δ →
      ∀ y ∈ closedBall x r, u y ≤ ↑(c * log (r^2) + B)) :
    ¬ Near volume (potential a u) (fun _ => 1) x := by
  intro hh
  obtain ⟨B,δ,hδ,hB⟩ := h
  obtain ⟨S,hS,hfin⟩ := near_iff.mp hh
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hS
  let R := min r δ
  have hR : 0 < R := lt_min hr hδ
  apply hc.not_gt
  apply (power_at x (a*c) hR).mp
  refine ⟨((measurable_id.sub measurable_const).norm.pow measurable_const).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun _ => power_nonneg _ (norm_nonneg _)))]
  have he : ball x R ⊆ S := (ball_subset_ball (min_le_left r δ)).trans hs
  refine finite_domination (C := exp (a*B)) ((lintegral_mono_set he).trans_lt hfin) ?_
  have hn : ∀ᵐ y : H n ∂volume, y ≠ x := by
    rw [ae_iff]
    simpa only [not_ne_iff,Set.ofPred_eq_eq_singleton] using
      (measure_singleton (μ := (volume : Measure (H n))) x)
  filter_upwards [ae_restrict_mem measurableSet_ball,ae_restrict_of_ae hn] with y hy hy'
  have hp := norm_sub_pos_iff.mpr hy'
  rw [unit_density]
  exact cost_lower ha hp (hB _ hp ((mem_ball_iff_norm.mp hy).le.trans (min_le_right _ _))
    _ (mem_closedBall_iff_norm.mpr le_rfl))

/-- An auxiliary power is locally integrable in the larger space even if
the original pole fills the whole zero slice. -/
theorem test_converges [NeZero k] (ha : 0 < a) (hd : a*d < (k:ℝ))
    {f : H (n+k) → WithBot ℝ}
    (h : ∃ B : ℝ, ∀ᶠ v in 𝓝 (incl n k x), last n k v ≠ 0 →
      (↑(d * log (‖last n k v‖^2) + B) : WithBot ℝ) < f v) :
    Near volume (potential a f) (fun _ => 1) (incl n k x) := by
  obtain ⟨B,hB⟩ := h
  obtain ⟨S,hS,hi⟩ := last_power x hd
  obtain ⟨T,hT,ho,ht⟩ := _root_.mem_nhds_iff.mp (inter_mem hS hB)
  refine near_iff.mpr ⟨T,ho.mem_nhds ht,?_⟩
  have hh := hi.mono_set (show T ⊆ S from fun _ hy => (hT hy).1)
  have hfin := (hasFiniteIntegral_iff_ofReal (f := fun v : H (n+k) =>
    radialPower (a*d) ‖last n k v‖) (Eventually.of_forall
      (fun _ => power_nonneg _ (norm_nonneg _)))).mp hh.hasFiniteIntegral
  refine finite_domination (C := exp (-(a*B))) hfin ?_
  filter_upwards [ae_restrict_mem ho.measurableSet,ae_restrict_of_ae
    (last_ae (k := k) n)] with v hv hv'
  rw [unit_density]
  exact cost_upper ha (norm_pos_iff.mpr hv') ((hT hv).2 hv').le

end ANNS.ChapterIII.SiuLevels

