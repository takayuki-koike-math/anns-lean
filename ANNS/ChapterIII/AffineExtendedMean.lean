module

public import ANNS.ChapterIII.PshLocalIntegrability

/-! # ANNS III.2.80. Formula (171) as an extended mean, and an ordinary integrable circle at each finite center. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

open scoped ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {U V : Set E} {f g : E → WithBot ℝ} {u v : E → ℝ} {x y a : E} {r b : ℝ}

def boundary (a v : E) (r : ℝ) (f : E → WithBot ℝ) (θ : ℝ) :=
  f (line a v (circleMap 0 r θ))

def extendedMean (a v : E) (r : ℝ) (f : E → WithBot ℝ) : WithBot ℝ :=
  ⨅ b : ℝ, (↑(circleAverage (clip b (f ∘ line a v)) 0 r : ℝ) : WithBot ℝ)

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem disk_extended_iff (ho : IsOpen U) :
    Psh U f ↔ UpperSemicontinuousOn f U ∧
    ∀ a v : E,v ≠ 0 → ∀ r : ℝ,0 < r → MapsTo (line a v) (closedBall 0 r) U →
      f a ≤ extendedMean a v r f := by
  rw [disk_iff ho]
  exact and_congr_right fun _ ↦
    ⟨fun h a v hv r hr hs ↦ le_ciInf (h a v hv r hr hs),
      fun h a v hv r hr hs b ↦ (h a v hv r hr hs).trans (ciInf_le (OrderBot.bddBelow _) b)⟩

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem formula_171_finite (hf : Psh U f) {v : E} (hv : v ≠ 0) (hr : 0 < r)
    (hs : MapsTo (line a v) (closedBall 0 r) U) (ha : f a ≠ ⊥) :
    (∀ᵐ θ ∂volume.restrict (Ioc 0 (2*π)),boundary a v r f θ ≠ ⊥) ∧
      IntegrableOn (realValue (boundary a v r f)) (Ioc 0 (2*π)) volume ∧
      realValue f a ≤ (2*π)⁻¹ * ∫ θ in (0:ℝ)..2*π, realValue (boundary a v r f) θ := by
  have hπ : 0 < 2*π := by positivity
  rw [le_inv_mul_iff₀ hπ,intervalIntegral.integral_of_le hπ.le]
  apply recover
  · have hm : MapsTo (line a v ∘ circleMap 0 r) (Icc 0 (2*π)) U :=
      fun θ _ ↦ hs (sphere_subset_closedBall (circleMap_mem_sphere 0 hr.le θ))
    have hu := hf.upper.comp ((line_cont _ _).comp (continuous_circleMap _ _)).continuousOn hm
    exact fun _ ↦ cut_integrable isCompact_Icc hu Ioc_subset_Icc_self measurableSet_Ioc
      (measure_Ioc_lt_top) _
  intro j
  have h := formula_171 hf hv hr hs (-(j:ℝ))
  rw [intervalIntegral.integral_of_le hπ.le] at h
  obtain ⟨c,hc⟩ := WithBot.ne_bot_iff_exists.mp ha
  have he : realValue f a = c := by simp [realValue,← hc]
  rw [he]
  exact (le_inv_mul_iff₀ hπ).mp (WithBot.coe_le_coe.mp (hc.le.trans h))

end ANNS.ChapterIII.Plurisubharmonic
