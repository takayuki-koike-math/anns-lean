module

public import ANNS.ChapterIII.TranslationIntegrability

/-! # ANNS III.2.107. Writing the weak bracket with its scalar convolution inside -/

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


theorem avg_schwartz (hK : Continuous K) (hs : HasCompactSupport K)
    (ε : ℝ) (f : Lp ℂ 2 μ) (φ : 𝓢(E,ℂ)) :
    avg K ε f (φ.toLp 2 μ) =
      ∫ x, conj (f x) * (∫ t,(K t : ℂ) * φ (x-ε • t) ∂μ) ∂μ := by
  let F (t x : E) := (K t : ℂ) * ⟪f x,φ (x-ε • t)⟫_ℂ
  have hi : Integrable (uncurry F) (μ.prod μ) := integrable_kernel hK hs ε f φ
  rw [show avg K ε f (φ.toLp 2 μ) = ∫ t, ∫ x,F t x ∂μ ∂μ from ?_,integral_integral_swap hi]
  · refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    simp only [F,RCLike.inner_apply]
    ring
  · refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    dsimp only
    rw [L2.inner_def,← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [shifted_schwartz (μ := μ) (ε • t) φ] with x hx
    simp only [F,hx]

end ANNS.ChapterIII.Friedrichs
