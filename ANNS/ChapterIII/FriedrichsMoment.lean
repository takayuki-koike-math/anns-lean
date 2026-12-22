module

public import ANNS.ChapterIII.FriedrichsCommutator

/-! # ANNS III.2.107. Cancellation of the derivative loss by the first moment -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open Set Function Filter Topology MeasureTheory LineDeriv
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
namespace ANNS.ChapterIII.Friedrichs
open L2Translations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {K : E → ℝ} {ε : ℝ}


def moment (μ : Measure E) (K : E → ℝ) := ∫ t, ‖K t‖ * ‖t‖ ∂μ

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] [NormedSpace ℝ E] [BorelSpace E] in
theorem moment_nonneg (K : E → ℝ) : 0 ≤ moment μ K :=
  integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)

theorem Factor.commute_avg (a : Factor E) (hK : Continuous K) (hs : HasCompactSupport K)
    (ε : ℝ) (f g : Lp ℂ 2 μ) :
    ‖avg K ε f (a.act g) - avg K ε (a.bar.act f) g‖ ≤
      ‖ε‖ * (moment μ K * (a.lip : ℝ) * ‖f‖ * ‖g‖) := by
  have hmc : Integrable (fun t ↦ ‖K t‖ * ‖t‖) μ :=
    (hK.norm.mul continuous_norm).integrable_of_hasCompactSupport
      (hs.norm.mul_right)
  rw [avg,avg,← integral_sub (bracket_integrable hK hs ε _ _) (bracket_integrable hK hs ε _ _)]
  have hI := ((bracket_integrable (μ := μ) hK hs ε f (a.act g)).sub
    (bracket_integrable hK hs ε (a.bar.act f) g)).norm
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono hI (hmc.mul_const (‖ε‖ * (a.lip : ℝ) * ‖f‖ * ‖g‖)) ?_).trans_eq ?_
  · intro t
    simp only [Pi.sub_apply]
    rw [← mul_sub,norm_mul,Complex.norm_real]
    refine (mul_le_mul_of_nonneg_left (a.commute_inner (ε • t) f g) (norm_nonneg _)).trans_eq ?_
    rw [norm_smul]
    ring
  · rw [integral_mul_const,moment]
    ring

end ANNS.ChapterIII.Friedrichs
