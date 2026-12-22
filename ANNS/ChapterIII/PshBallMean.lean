module

public import ANNS.ChapterIII.BallCircleAverage

/-! # ANNS III.2.82. The normalized ball submean inequality by invariance of every additive Haar measure. -/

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

theorem ball_fubini (μ : Measure E) [μ.IsAddHaarMeasure] (hu : UpperSemicontinuousOn f U)
    (hs : closedBall a r ⊆ U) (b : ℝ) :
    ∫ y in ball (0:E) r, orbitMean f a b y ∂μ = ∫ x in ball a r, cut b f x ∂μ := by
  have ht := phase_integrable μ hu hs b
  have he := integral_integral_swap (f := fun y t ↦ cut b f (phase a (y,t))) ht
  have h (t : ℝ) : (∫ y in ball (0:E) r, cut b f (phase a (y,t)) ∂μ) =
      ∫ x in ball a r, cut b f x ∂μ :=
    phase_ball μ (phase_unit t) a r (cut b f)
  simp_rw [orbitMean_eq]
  rw [integral_const_mul,he]
  simp_rw [h]
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc,sub_zero,
    max_eq_left (by positivity : 0 ≤ 2*π),inv_mul_cancel_left₀ (by positivity)]

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] in
theorem Psh.orbit (hf : Psh U f) (hs : closedBall a r ⊆ U)
    (hy : y ∈ closedBall (0:E) r) (b : ℝ) :
    cut b f a ≤ orbitMean f a b y := by
  by_cases he : y = 0
  · subst y
    simp only [orbitMean,show line a 0 = (fun _ ↦ a) by funext z; simp [line]]
    change cut b f a ≤ circleAverage (fun _ ↦ cut b f a) 0 1
    rw [circleAverage_const]
  have h := (hf.slice a y he).circle zero_lt_one
    (show closedBall 0 1 ⊆ line a y ⁻¹' U from fun _ hz ↦ hs (line_ball a hy hz)) b
  have h₀ : clip b (f ∘ line a y) 0 = cut b f a := by simp [clip,cut,line_zero]
  exact h₀ ▸ h

theorem Psh.ball_cut (hf : Psh U f) (μ : Measure E) [μ.IsAddHaarMeasure]
    (hs : closedBall a r ⊆ U) (b : ℝ) :
    μ.real (ball a r) * cut b f a ≤ ∫ x in ball a r, cut b f x ∂μ := by
  have h := phase_ball μ (show ‖(1:ℂ)‖ = 1 from norm_one) a r (fun _ ↦ cut b f a)
  rw [← ball_fubini μ hf.upper hs,← smul_eq_mul,← setIntegral_const,← h]
  apply integral_mono_ae (integrableOn_const measure_ball_lt_top.ne) (orbit_integrable μ hf.upper hs b)
  filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
  exact hf.orbit hs (ball_subset_closedBall hy) b

end ANNS.ChapterIII.Plurisubharmonic
