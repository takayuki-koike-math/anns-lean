module

public import ANNS.ChapterIII.WeakTranslationBrackets

/-! # ANNS III.2.107. Continuity, zero scale and density of smooth probes -/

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


theorem avg_left (hK : Continuous K) (hs : HasCompactSupport K) (ε : ℝ) (g : Lp ℂ 2 μ) :
    Continuous (fun f : Lp ℂ 2 μ ↦ avg K ε f g) := by
  have hi : Integrable (fun t ↦ K t • shift μ (ε • t) g) μ :=
    (hK.smul ((shift_continuous μ g).comp (continuous_const.smul continuous_id))).integrable_of_hasCompactSupport
      hs.smul_right
  have he (f : Lp ℂ 2 μ) : avg K ε f g =
      ⟪f,∫ t, K t • shift μ (ε • t) g ∂μ⟫_ℂ := by
    rw [← integral_inner hi]
    simp only [avg,← Complex.coe_smul,inner_smul_right]
  simp_rw [he]
  exact continuous_id.inner continuous_const

theorem avg_right (hK : Continuous K) (hs : HasCompactSupport K) (ε : ℝ) (f : Lp ℂ 2 μ) :
    Continuous (fun g : Lp ℂ 2 μ ↦ avg K ε f g) := by
  simp_rw [← avg_symm K ε f]
  exact Complex.continuous_conj.comp (avg_left hK hs _ _)

theorem avg_limit (hK : Continuous K) (hs : HasCompactSupport K) (hn : ∫ t,K t ∂μ = 1)
    (f g : Lp ℂ 2 μ) : Tendsto (fun r : ℝ ↦ avg K r f g) (𝓝 0) (𝓝 ⟪f,g⟫_ℂ) := by
  have he : (∫ t,(K t : ℂ) * ⟪f,g⟫_ℂ ∂μ) = ⟪f,g⟫_ℂ := by
    rw [integral_mul_const,integral_complex_ofReal,hn,Complex.ofReal_one,one_mul]
  conv_rhs => rw [← he]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun t ↦ ‖K t‖ * (‖f‖ * ‖g‖)) (Eventually.of_forall fun r ↦
      (bracket_integrable hK hs r f g).aestronglyMeasurable)
    (Eventually.of_forall fun r ↦ ae_of_all _ fun t ↦ ?_)
    ((hK.integrable_of_hasCompactSupport hs).norm.mul_const _) (ae_of_all _ fun t ↦ ?_)
  · rw [norm_mul,Complex.norm_real]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    simpa only [shift_norm] using norm_inner_le_norm (𝕜 := ℂ) f (shift μ (r • t) g)
  · have ht : Tendsto (fun r : ℝ ↦ r • t) (𝓝 0) (𝓝 0) := by
      simpa using (show Continuous (fun r : ℝ ↦ r • t) by fun_prop).tendsto 0
    exact tendsto_const_nhds.mul
      (tendsto_const_nhds.inner ((shift_tendsto_zero μ g).comp ht))

end ANNS.ChapterIII.Friedrichs
