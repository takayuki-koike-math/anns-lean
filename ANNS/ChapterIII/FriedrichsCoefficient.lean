module

public import ANNS.ChapterIII.WeakTranslationBrackets

/-! # ANNS III.2.107. A compact coefficient and its actual bounded multiplication operator -/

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


structure Factor (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  val : E → ℂ
  smooth : ContDiff ℝ 1 val
  compact : HasCompactSupport val

namespace Factor

def bar (a : Factor E) : Factor E where
  val x := conj (a.val x)
  smooth := Complex.conjCLE.contDiff.comp a.smooth
  compact := a.compact.comp_left (g := conj) (map_zero _)

def lip (a : Factor E) : NNReal :=
  (ContDiff.lipschitzWith_of_hasCompactSupport a.compact a.smooth (by simp)).choose

omit [FiniteDimensional ℝ E] [BorelSpace E] [MeasurableSpace E] in
theorem lipschitz (a : Factor E) : LipschitzWith a.lip a.val :=
  (ContDiff.lipschitzWith_of_hasCompactSupport a.compact a.smooth (by simp)).choose_spec

def bounded (a : Factor E) (μ : Measure E) : Lp ℂ ⊤ μ :=
  (a.smooth.continuous.memLp_top_of_hasCompactSupport a.compact μ).toLp _

def act (a : Factor E) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL μ ⊤ 2 2 (a.bounded μ)

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem act_ae (a : Factor E) (f : Lp ℂ 2 μ) :
    a.act f =ᵐ[μ] fun x ↦ a.val x * f x := by
  have he : a.bounded μ =ᵐ[μ] a.val :=
    (a.smooth.continuous.memLp_top_of_hasCompactSupport a.compact μ).coeFn_toLp
  refine ((ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) (a.bounded μ) f).trans ?_
  filter_upwards [he] with x hx
  simp only [hx,ContinuousLinearMap.mul_apply']

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem adjoint (a : Factor E) (f g : Lp ℂ 2 μ) :
    ⟪a.bar.act f,g⟫_ℂ = ⟪f,a.act g⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [a.bar.act_ae f,a.act_ae g] with x hx hy
  rw [hx,hy]
  simp only [RCLike.inner_apply,bar,map_mul,starRingEnd_self_apply]
  ring

end Factor

end ANNS.ChapterIII.Friedrichs
