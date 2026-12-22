module

public import ANNS.ChapterIII.TruncationLimit
public import ANNS.ChapterIII.PshBallMean

/-! # ANNS III.2.82. Finite centers, the full ball inequality and rigidity of upper semicontinuous representatives. -/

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

omit [NormedSpace ℂ E] [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] in
theorem small_balls {W : Set E} (h : W ∈ 𝓝 x) :
    ∃ r : ℝ, 0 < r ∧ closedBall x r ⊆ W :=
  Metric.nhds_basis_closedBall.mem_iff.mp h

omit [BorelSpace E] in
theorem ball_pos (μ : Measure E) [μ.IsAddHaarMeasure] (a : E) (hr : 0 < r) :
    0 < μ.real (ball a r) := by
  let := FiniteDimensional.proper ℂ E
  exact ENNReal.toReal_pos (measure_ball_pos μ a hr).ne' measure_ball_lt_top.ne

theorem Psh.finite_ball (hf : Psh U f) (μ : Measure E) [μ.IsAddHaarMeasure]
    (hs : closedBall a r ⊆ U) (ha : f a ≠ ⊥) :
    (∀ᵐ z ∂μ.restrict (ball a r), f z ≠ ⊥) ∧ IntegrableOn (realValue f) (ball a r) μ ∧
      μ.real (ball a r) * realValue f a ≤ ∫ z in ball a r, realValue f z ∂μ := by
  let := FiniteDimensional.proper ℂ E
  apply recover
  · exact fun _ ↦ cut_integrable (isCompact_closedBall a r) (hf.upper.mono hs)
      ball_subset_closedBall measurableSet_ball measure_ball_lt_top _
  intro n
  exact (mul_le_mul_of_nonneg_left (finite_cut ha _) measureReal_nonneg).trans (hf.ball_cut μ hs _)

theorem Psh.ball_mean (hf : Psh U f) (μ : Measure E) [μ.IsAddHaarMeasure]
    (hs : closedBall a r ⊆ U) (ha : f a ≠ ⊥) (hr : 0 < r) :
    realValue f a ≤ (μ.real (ball a r))⁻¹ * ∫ z in ball a r, realValue f z ∂μ :=
  (le_inv_mul_iff₀ (ball_pos μ a hr)).mpr (hf.finite_ball μ hs ha).2.2

theorem Psh.le_of_ae (hf : Psh U f) (ho : IsOpen U) (hg : UpperSemicontinuousOn g U)
    (he : f ≤ᵐ[μ.restrict U] g) (hx : x ∈ U) : f x ≤ g x := by
  by_contra! h
  obtain ⟨t,ht,hf'⟩ := exists_between h
  obtain ⟨b,rfl⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt ht)
  have hb : ∀ᶠ y in 𝓝 x, g y < (b : WithBot ℝ) := by
    rw [← ho.nhdsWithin_eq hx]
    exact hg x hx _ ht
  obtain ⟨r,hr,hs⟩ := small_balls (inter_mem (ho.mem_nhds hx)
    (show {y | g y < (b : WithBot ℝ)} ∈ 𝓝 x from hb))
  have hU : closedBall x r ⊆ U := hs.trans inter_subset_left
  have hh : cut b f =ᵐ[μ.restrict (ball x r)] fun _ ↦ b := by
    filter_upwards [ae_restrict_mem measurableSet_ball,ae_restrict_of_ae_restrict_of_subset
      (ball_subset_closedBall.trans hU) he] with y hy hk
    exact le_antisymm (cut_le.mpr ⟨le_rfl,hk.trans (le_of_lt
      (hs (ball_subset_closedBall hy)).2)⟩) (cut_order _ _ _).1
  have hd := hf.ball_cut μ hU b
  rw [integral_congr_ae hh,setIntegral_const,smul_eq_mul] at hd
  exact hf'.not_ge ((cut_order b f x).2.trans
    (WithBot.coe_le_coe.mpr (le_of_mul_le_mul_left hd (ball_pos μ x hr))))

theorem unique_ae (ho : IsOpen U) (hf : Psh U f) (hg : Psh U g)
    (he : f =ᵐ[μ.restrict U] g) : EqOn f g U :=
  fun _ hx ↦ le_antisymm (hf.le_of_ae ho hg.upper he.le hx) (hg.le_of_ae ho hf.upper he.symm.le hx)

end ANNS.ChapterIII.Plurisubharmonic
