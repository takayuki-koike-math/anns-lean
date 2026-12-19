module

public import ANNS.ChapterI.WeakDerivativeTranslations
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.MeasureTheory.Function.L2Space

/-! # ANNS III.2.107. Translation brackets at any regularization scale -/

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


/-- Matrix element of convolution, with the scale placed on translations. -/
def avg (K : E → ℝ) (ε : ℝ) (f g : Lp ℂ 2 μ) : ℂ :=
  ∫ t, (K t : ℂ) * ⟪f,shift μ (ε • t) g⟫_ℂ ∂μ

theorem bracket_continuous (ε : ℝ) (f g : Lp ℂ 2 μ) :
    Continuous (fun t ↦ ⟪f,shift μ (ε • t) g⟫_ℂ) :=
  continuous_const.inner ((shift_continuous μ g).comp (continuous_const.smul continuous_id))

theorem bracket_integrable (hK : Continuous K) (hs : HasCompactSupport K)
    (ε : ℝ) (f g : Lp ℂ 2 μ) :
    Integrable (fun t ↦ (K t : ℂ) * ⟪f,shift μ (ε • t) g⟫_ℂ) μ :=
  ((Complex.continuous_ofReal.comp hK).mul (bracket_continuous ε f g)).integrable_of_hasCompactSupport
    ((hs.comp_left (g := Complex.ofReal) Complex.ofReal_zero).mul_right)

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
theorem shift_cancel (t : E) (u : Lp ℂ 2 μ) : shift μ t (shift μ (-t) u) = u := by
  apply Lp.ext
  filter_upwards [shift_ae μ t (shift μ (-t) u),
    (measurePreserving_add_left μ (-t)).quasiMeasurePreserving.ae (shift_ae μ (-t) u)] with x hx he
  rw [hx,he,neg_neg,add_neg_cancel_left]

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
theorem shift_symm (t : E) (f g : Lp ℂ 2 μ) :
    ⟪shift μ (-t) f,g⟫_ℂ = ⟪f,shift μ t g⟫_ℂ := by
  rw [← (shift μ t).inner_map_map,shift_cancel]

omit [FiniteDimensional ℝ E] in
theorem avg_symm (K : E → ℝ) (ε : ℝ) (f g : Lp ℂ 2 μ) :
    conj (avg K (-ε) g f) = avg K ε f g := by
  simp only [avg,← integral_conj,map_mul,Complex.conj_ofReal,inner_conj_symm,neg_smul,shift_symm]

end ANNS.ChapterIII.Friedrichs
