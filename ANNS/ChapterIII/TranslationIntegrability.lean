module

public import ANNS.ChapterIII.WeakTranslationBrackets

/-! # ANNS III.2.107. Absolute convergence of the two-variable kernels -/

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


omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem abs_pair (f g : Lp ℂ 2 μ) :
    (∫ x, ‖⟪f x,g x⟫_ℂ‖ ∂μ) ≤ ‖f‖ ^ 2 + ‖g‖ ^ 2 := by
  have he (u : Lp ℂ 2 μ) :
      (∫ x, RCLike.re ⟪u x,u x⟫_ℂ ∂μ) = ‖u‖ ^ 2 := by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),L2.inner_def]
    exact integral_re (L2.integrable_inner (𝕜 := ℂ) u u)
  rw [← he,← he,← integral_add (L2.integrable_inner (𝕜 := ℂ) f f).re
    (L2.integrable_inner (𝕜 := ℂ) g g).re]
  refine integral_mono (L2.integrable_inner (𝕜 := ℂ) f g).norm
    ((L2.integrable_inner (𝕜 := ℂ) f f).re.add (L2.integrable_inner (𝕜 := ℂ) g g).re) ?_
  intro x
  refine (norm_inner_le_norm _ _).trans ?_
  change _ ≤ RCLike.re ⟪f x,f x⟫_ℂ + RCLike.re ⟪g x,g x⟫_ℂ
  rw [← InnerProductSpace.norm_sq_eq_re_inner,← InnerProductSpace.norm_sq_eq_re_inner]
  nlinarith [sq_nonneg (‖f x‖-‖g x‖)]

theorem shifted_schwartz (t : E) (φ : 𝓢(E,ℂ)) :
    shift μ t (φ.toLp 2 μ) =ᵐ[μ] fun x ↦ φ (x-t) := by
  filter_upwards [shift_ae μ t (φ.toLp 2 μ),
    (measurePreserving_add_left μ (-t)).quasiMeasurePreserving.ae (φ.coeFn_toLp 2 μ)]
    with x hx he
  rw [hx,he,sub_eq_neg_add]

theorem integrable_kernel (hK : Continuous K) (hs : HasCompactSupport K)
    (ε : ℝ) (f : Lp ℂ 2 μ) (φ : 𝓢(E,ℂ)) :
    Integrable (fun p : E × E ↦ (K p.1 : ℂ) * ⟪f p.2,φ (p.2 - ε • p.1)⟫_ℂ) (μ.prod μ) := by
  have hm : StronglyMeasurable (fun p : E × E ↦
      (K p.1 : ℂ) * ⟪f p.2,φ (p.2 - ε • p.1)⟫_ℂ) :=
    (Complex.continuous_ofReal.comp (hK.comp continuous_fst)).stronglyMeasurable.mul
      (((Lp.stronglyMeasurable f).comp_measurable measurable_snd).inner
        (φ.continuous.comp (continuous_snd.sub (continuous_const.smul continuous_fst))).stronglyMeasurable)
  let G (t : E) := shift μ (ε • t) (φ.toLp 2 μ)
  have he (t : E) : (fun x ↦ (K t : ℂ) * ⟪f x,φ (x - ε • t)⟫_ℂ)
      =ᵐ[μ] fun x ↦ (K t : ℂ) * ⟪f x,G t x⟫_ℂ := by
    filter_upwards [shifted_schwartz (μ := μ) (ε • t) φ] with x hx
    rw [← hx]
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨ae_of_all _ fun t ↦ ?_,?_⟩
  · exact ((L2.integrable_inner f (G t)).const_mul (K t : ℂ)).congr (he t).symm
  refine ((hK.integrable_of_hasCompactSupport hs).norm.mul_const
    (‖f‖ ^ 2 + ‖φ.toLp 2 μ‖ ^ 2)).mono' hm.norm.integral_prod_right'.aestronglyMeasurable ?_
  apply ae_of_all
  intro t
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ ↦ norm_nonneg _))]
  refine (integral_congr_ae ((he t).fun_comp norm)).trans_le ?_
  simp only [Function.comp_apply,norm_mul,Complex.norm_real,integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simpa only [G,shift_norm] using abs_pair f (G t)

end ANNS.ChapterIII.Friedrichs
