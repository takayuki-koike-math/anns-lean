module

public import ANNS.ChapterIII.WeightKernel

/-! # ANNS III.2.113. Uniform submean comparison at a fixed multiple of the convolution scale. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.MetricRegularization

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 5000
open Set Function Filter Topology
open scoped ContDiff Topology Classical
open ANNS.ChapterIII ANNS.OneVariable ANNS.ChapterIII.Plurisubharmonic LelongNumber
open Real InnerProductSpace MeasureTheory Metric

variable {b c r R M : ℝ}
open ComplexTangent Mollifier Representation
open scoped ENNReal
variable {n : ℕ} {U V : Set (H n)} {x y w z : H n} {s t A : ℝ}
    {u : H n → WithBot ℝ} {f : H n → ℝ}

theorem rep_ball (hu : RepOn U f u) (hs : closedBall w t ⊆ U)
    (he : u w = (c : WithBot ℝ)) :
    IntegrableOn f (ball w t) volume ∧
    volume.real (ball w t) * c ≤ ∫ z in ball w t, f z := by
  have hne : u w ≠ ⊥ := by rw [he]; exact WithBot.coe_ne_bot
  obtain ⟨-,hi,hm⟩ := hu.psh.finite_ball volume hs hne
  have h : realValue u =ᵐ[volume.restrict (ball w t)] f := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (ball_subset_closedBall.trans hs) hu.ae] with y hy
    simp [realValue,hy,Plane.ofReal]
  rw [integral_congr_ae h,show realValue u w = c by simp [realValue,he]] at hm
  exact ⟨Integrable.congr hi h,hm⟩

theorem rep_le (hu : RepOn U f u) (hs : ball w t ⊆ U)
    (h : ∀ z ∈ ball w t, u z ≤ (b : WithBot ℝ)) :
    ∀ᵐ z ∂volume.restrict (ball w t), f z ≤ b := by
  filter_upwards [ae_restrict_mem measurableSet_ball,
    ae_restrict_of_ae_restrict_of_subset hs hu.ae] with y hy hy'
  exact WithBot.coe_le_coe.mp (hy'.symm.le.trans (h y hy))

theorem compare_peak (hu : RepOn U f u) (ha : 3 ≤ A) (hr : 0 < r)
    (hs : closedBall x (A*r) ⊆ U) (hw : w ∈ closedBall x r) (he : u w = (c : WithBot ℝ))
    (ht : ∀ z ∈ closedBall x (A*r), u z ≤ (↑(c + M) : WithBot ℝ)) :
    ∀ z ∈ closedBall x (A*r), u z ≤ (↑(smooth r f x + comparisonCost n * M) : WithBot ℝ) := by
  have hs' : closedBall w (2*r) ⊆ closedBall x (A*r) := by
    intro y hy
    exact mem_closedBall.mpr ((dist_triangle y w x).trans (by
      nlinarith [mem_closedBall.mp hy,mem_closedBall.mp hw]))
  obtain ⟨hi,hm⟩ := rep_ball hu (hs'.trans hs) he
  have hb := rep_le hu (ball_subset_closedBall.trans (hs'.trans hs))
    (fun _ h => ht _ (hs' (ball_subset_closedBall h)))
  have hd := mean_cost hr hw hi hb hm
  intro z hz
  exact (ht _ hz).trans (WithBot.coe_le_coe.mpr (by linarith))

/-- Uniform control of all nearby peaks by the convolution. It holds at singular
centers, including the polar set. -/
theorem comparison (ho : IsOpen U) (hu : RepOn U f u) (hx : x ∈ U) (ha : 3 ≤ A) :
    ∃ C R : ℝ, 0 ≤ C ∧ 0 < R ∧ ∀ᶠ y in 𝓝 x, ∀ r : ℝ, 0 < r → A*r ≤ R →
      closedBall y (A*r) ⊆ U ∧ ∀ z ∈ closedBall y (A*r),
        u z ≤ (↑(smooth r f y + C) : WithBot ℝ) := by
  have hd : U ⊆ closure {z | u z ≠ ⊥} := by
    apply Plurisubharmonic.dense_finite (μ := volume) ho
    filter_upwards [hu.ae] with z hz
    rw [hz]
    exact WithBot.coe_ne_bot
  obtain ⟨C,R,hC,hR,he⟩ := scale_peak ho hu.psh hd hx (show 1 ≤ A by linarith)
  refine ⟨comparisonCost n * C,R,mul_nonneg (cost_pos _).le hC,hR,?_⟩
  filter_upwards [he] with y hy
  intro r hr ht
  obtain ⟨hs,w,hw,c,hc,hm⟩ := hy r hr ht
  exact ⟨hs,compare_peak hu ha hr hs hw hc hm⟩

end ANNS.ChapterIII.MetricRegularization
