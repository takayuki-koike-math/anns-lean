module

public import ANNS.ChapterIII.TranslationFubini
public import ANNS.ChapterIII.TranslationParts
public import ANNS.ChapterIII.WeakTranslationLimits

/-! # ANNS III.2.107. Weak divergence equations averaged against arbitrary square-integrable data -/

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


theorem avg_derivative (hK : ContDiff ℝ 1 K) (hs : HasCompactSupport K)
    (ε : ℝ) (f : Lp ℂ 2 μ) (φ : 𝓢(E,ℂ)) (v : E) :
    (ε : ℂ) * avg K ε f ((∂_{v} φ).toLp 2 μ) = avg (dk K v) ε f (φ.toLp 2 μ) := by
  rw [avg_schwartz hK.continuous hs,avg_schwartz (dk_continuous hK v) (dk_support hs v),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [mul_left_comm,translation_parts hK hs]

variable {ι : Type*} [Fintype ι] {d : ι → E} {u : Lp ℂ 2 μ} {U : ι → Lp ℂ 2 μ}

/-- The weak equation u = −∑ ∂ᵢUᵢ, with independent directions. -/
def Div (d : ι → E) (u : Lp ℂ 2 μ) (U : ι → Lp ℂ 2 μ) : Prop :=
  ∀ φ : 𝓢(E,ℂ), ⟪u,φ.toLp 2 μ⟫_ℂ = ∑ i,⟪U i,(∂_{d i} φ).toLp 2 μ⟫_ℂ

theorem Div.translate (h : Div d u U) (t : E) (φ : 𝓢(E,ℂ)) :
    ⟪u,shift μ t (φ.toLp 2 μ)⟫_ℂ =
      ∑ i,⟪U i,shift μ t ((∂_{d i} φ).toLp 2 μ)⟫_ℂ := by
  have e (ψ : 𝓢(E,ℂ)) : (SchwartzMap.compSubConstCLM ℂ t ψ).toLp 2 μ = shift μ t (ψ.toLp 2 μ) :=
    Lp.ext (((SchwartzMap.compSubConstCLM ℂ t ψ).coeFn_toLp 2 μ).trans
      (shifted_schwartz (μ := μ) t ψ).symm)
  simpa only [WeakJets.schwartz_shift_line,e] using h (SchwartzMap.compSubConstCLM ℂ t φ)

theorem Div.smooth (h : Div d u U) (hK : ContDiff ℝ 1 K) (hs : HasCompactSupport K)
    (ε : ℝ) (φ : 𝓢(E,ℂ)) :
    (ε : ℂ) * avg K ε u (φ.toLp 2 μ) = ∑ i, avg (dk K (d i)) ε (U i) (φ.toLp 2 μ) := by
  simp_rw [← avg_derivative hK hs]
  rw [← Finset.mul_sum]
  congr 1
  simp only [avg,h.translate,Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ ↦ bracket_integrable hK.continuous hs ε (U i)
    ((∂_{d i} φ).toLp 2 μ))]

theorem Div.averaged (h : Div d u U) (hK : ContDiff ℝ 1 K) (hs : HasCompactSupport K)
    (ε : ℝ) (g : Lp ℂ 2 μ) :
    (ε : ℂ) * avg K ε u g = ∑ i, avg (dk K (d i)) ε (U i) g := by
  exact (SchwartzMap.denseRange_toLpCLM (E := E) (F := ℂ) (μ := μ) (p := 2)
    (by simp)).induction_on g
    (isClosed_eq (continuous_const.mul (avg_right hK.continuous hs ε u))
      (continuous_finsetSum _ (fun i _ ↦ avg_right (dk_continuous hK (d i))
        (dk_support hs (d i)) ε (U i))))
    (h.smooth hK hs ε)

end ANNS.ChapterIII.Friedrichs
