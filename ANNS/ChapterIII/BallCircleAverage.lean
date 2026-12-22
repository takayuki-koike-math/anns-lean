module

public import ANNS.ChapterIII.BallPhase
public import ANNS.ChapterIII.TruncatedFunction

/-! # ANNS III.2.82. Integrability of the angular average on a ball by product-measure bounds. -/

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

open scoped Pointwise

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] in
theorem line_ball (a : E) (hy : y ∈ closedBall (0:E) r) :
    MapsTo (line a y) (closedBall 0 1) (closedBall a r) := by
  intro w hw
  simp only [mem_closedBall_zero_iff] at hw hy
  rw [mem_closedBall_iff_norm,line,add_sub_cancel_left,norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hw).trans hy

def phase (a : E) (p : E × ℝ) : E := line a p.1 (circleMap 0 1 p.2)

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] in
theorem phase_cont (a : E) : Continuous (phase a) :=
  continuous_const.add (((continuous_circleMap _ _).comp continuous_snd).smul continuous_fst)

theorem phase_unit (t : ℝ) : ‖circleMap (0:ℂ) 1 t‖ = 1 :=
  mem_sphere_zero_iff_norm.mp (circleMap_mem_sphere 0 zero_le_one t)

theorem phase_integrable (μ : Measure E) [μ.IsAddHaarMeasure]
    (hu : UpperSemicontinuousOn f U) (hs : closedBall a r ⊆ U) (b : ℝ) :
    Integrable (fun p : E × ℝ ↦ cut b f (phase a p))
      ((μ.restrict (ball (0:E) r)).prod (volume.restrict (Ioc 0 (2*π)))) := by
  let := FiniteDimensional.proper ℂ E
  let K := closedBall (0:E) r ×ˢ Icc 0 (2*π)
  have hk : IsCompact K := (isCompact_closedBall _ _).prod isCompact_Icc
  have hm : MapsTo (phase a) K U :=
    fun p hp ↦ hs (line_ball a hp.1 (sphere_subset_closedBall (circleMap_mem_sphere _ zero_le_one _)))
  rw [Measure.prod_restrict]
  exact cut_integrable hk (hu.comp (phase_cont a).continuousOn hm)
    (prod_mono ball_subset_closedBall Ioc_subset_Icc_self) (measurableSet_ball.prod measurableSet_Ioc)
    (lt_of_le_of_lt (measure_mono (prod_mono ball_subset_closedBall Ioc_subset_Icc_self))
      hk.measure_lt_top) b

def orbitMean (f : E → WithBot ℝ) (a : E) (b : ℝ) (y : E) :=
  circleAverage (clip b (f ∘ line a y)) 0 1

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] in
theorem orbitMean_eq (a y : E) (f : E → WithBot ℝ) (b : ℝ) :
    orbitMean f a b y = (2 * π)⁻¹ * ∫ t in Ioc 0 (2*π), cut b f (phase a (y,t)) := by
  rw [orbitMean,circleAverage_def,smul_eq_mul,intervalIntegral.integral_of_le (by positivity)]
  rfl

theorem orbit_integrable (μ : Measure E) [μ.IsAddHaarMeasure] (hu : UpperSemicontinuousOn f U)
    (hs : closedBall a r ⊆ U) (b : ℝ) :
    IntegrableOn (orbitMean f a b) (ball (0:E) r) μ := by
  simp only [IntegrableOn,funext (fun y ↦ orbitMean_eq a y f b)]
  exact (phase_integrable μ hu hs b).integral_prod_left.const_mul _

end ANNS.ChapterIII.Plurisubharmonic
