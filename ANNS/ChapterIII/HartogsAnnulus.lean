module

public import ANNS.ChapterIII.HartogsContour

/-! # ANNS III.2.147. Radius independence on annuli and equality on full fibers -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 220000

open Complex Set Filter Metric Oka.Cauchy
open scoped Topology Classical
namespace ANNS.ChapterIII.Hartogs.Figure

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {U : Set (E × ℂ)} {f : E × ℂ → ℂ} {D : Set E} {p : E × ℂ} {z : E} {w : ℂ}
    {r s R ρ σ : ℝ}

omit [FiniteDimensional ℂ E] in
theorem vertical (h : AnalyticAt ℂ f (z,w)) :
    DifferentiableAt ℂ (fun y => f (z,y)) w :=
  h.differentiableAt.comp w ((differentiableAt_const z).prodMk differentiableAt_id)

omit [FiniteDimensional ℂ E] in
theorem annulus (hw : p.2 ∈ ball 0 ρ) (he : ρ ≤ σ)
    (hf : ∀ y : ℂ,ρ ≤ ‖y‖ → ‖y‖ ≤ σ → AnalyticAt ℂ f (p.1,y)) :
    contour f σ p = contour f ρ p := by
  have ht : ‖p.2‖ < ρ := by simpa [Metric.mem_ball] using hw
  have hd (y : ℂ) (h : y ∈ closedBall (0:ℂ) σ \ ball 0 ρ) :
      DifferentiableAt ℂ (fun y => (y-p.2)⁻¹ • f (p.1,y)) y := by
    simp only [Set.mem_sdiff,mem_closedBall,dist_zero_right,mem_ball,not_lt] at h
    exact ((differentiableAt_id.sub_const p.2).inv
      (sub_ne_zero.mpr (fun e => (h.2.not_gt (by rwa [show y = p.2 from e]))))).smul
        (vertical (hf y h.2 h.1))
  unfold contour
  apply congrArg ((2 * (Real.pi : ℂ) * I)⁻¹ * ·)
  apply circleIntegral_eq_of_differentiable_on_annulus_off_countable
    (lt_of_le_of_lt (norm_nonneg _) ht) he countable_empty
  · exact fun y hy => (hd y hy).continuousAt.continuousWithinAt
  exact fun y hy => hd y ⟨ball_subset_closedBall hy.1.1,
    fun h => hy.1.2 (ball_subset_closedBall h)⟩

omit [FiniteDimensional ℂ E] in
theorem cauchy (hw : p.2 ∈ ball 0 ρ)
    (hf : ∀ y ∈ closedBall (0:ℂ) ρ,AnalyticAt ℂ f (p.1,y)) :
    contour f ρ p = f p := by
  let k := 2 * (Real.pi : ℂ) * I
  have hk : k ≠ 0 := by simp [k, Real.pi_ne_zero, I_ne_zero]
  have h : (∮ y in C(0, ρ), (y - p.2)⁻¹ • f (p.1,y)) = k • f p := by
    apply circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
      (f := fun y => f (p.1,y)) countable_empty hw
    · exact fun y hy => (vertical (hf y hy)).continuousAt.continuousWithinAt
    exact fun y hy => vertical (hf y (ball_subset_closedBall hy.1))
  rw [contour,h,smul_eq_mul,inv_mul_cancel_left₀ hk]

end ANNS.ChapterIII.Hartogs.Figure