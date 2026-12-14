module

public import ANNS.ChapterI.CarlemanCoercive
public import ANNS.ChapterI.CarlemanSupport

/-! # Control of unweighted first derivatives by derivatives of the weighted unknown
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace ANNS.Carleman
open Metric

variable {n : ℕ} {a : Mat n} {u v φ : Scalar n} {Y Z : Vec n} {x : X n}

def cost (τ : ℝ) (u : Scalar n) (x : X n) := size (dx u x) + τ^2 * (u x)^2

theorem cost_nonneg (τ : ℝ) (u : Scalar n) (x : X n) : 0 ≤ cost τ u x :=
  add_nonneg (size_nonneg _) (by positivity)

theorem cost_lift (hp : ContDiff ℝ ∞ φ) (hu : ContDiff ℝ ∞ u)
    (s : ℝ) {τ : ℝ} (hτ : 1 ≤ τ) (x : X n) :
    (weight φ s τ x)^2 * cost 1 u x ≤
      (2 + 2 * size (dx φ x)) * cost τ (lift φ s τ u) x := by
  let w := weight φ s τ x
  let v := lift φ s τ u
  have hh : w^2 * size (dx u x) ≤
      2*size (dx v x) + 2 * (τ^2 * (v x)^2) * size (dx φ x) := by
    simp only [size,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have he : dx v x i = w * dx u x i + τ * v x * dx φ x i := d_lift hp s τ hu x i
    rw [he]
    linarith only [sq_nonneg (w * dx u x i + 2 * τ * v x * dx φ x i)]
  have he : w^2 * (u x)^2 = (v x)^2 := (mul_pow w (u x) 2).symm
  have h₂ : (v x)^2 ≤ τ^2*(v x)^2 :=
    le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hτ)
  change w^2 * cost 1 u x ≤ _ * cost τ v x
  unfold cost
  linarith only [hh,he,h₂,mul_nonneg (size_nonneg (dx φ x)) (size_nonneg (dx v x)),
    sq_nonneg (v x)]

def Good (a : Mat n) (φ : Scalar n) (H B : ℝ) (x : X n) : Prop :=
  Coercive a φ H x ∧ (H - op a φ x)^2 ≤ B ∧ 2 + 2 * size (dx φ x) ≤ B

theorem good_near (ha : Regular a) (hp : ContDiff ℝ ∞ φ) (H : ℝ)
    (hh : ∀ᶠ y in 𝓝 x,Coercive a φ H y) :
    ∃ B : ℝ,0 < B ∧ ∀ᶠ y in 𝓝 x,Good a φ H B y := by
  have ho : Continuous (op a φ) := (div_smooth (flux_smooth ha hp)).continuous
  have hd : Continuous (dx φ) := continuous_pi (fun i ↦ (d_smooth i hp).continuous)
  have h₁ : Continuous (fun y ↦ (H-op a φ y)^2) := (continuous_const.sub ho).pow 2
  have h₂ : Continuous (fun y ↦ 2 + 2 * size (dx φ y)) :=
    continuous_const.add (continuous_const.mul (continuous_size.comp hd))
  let B := (H - op a φ x)^2 + 2 + 2 * size (dx φ x) + 1
  have hn := size_nonneg (dx φ x)
  have ha' := sq_nonneg (H - op a φ x)
  refine ⟨B,by unfold B; linarith,?_⟩
  filter_upwards [hh,h₁.continuousAt.eventually (gt_mem_nhds
    (show (H-op a φ x)^2 < B by unfold B; linarith)),h₂.continuousAt.eventually (gt_mem_nhds
    (show 2 + 2*size (dx φ x) < B by unfold B; linarith))] with y hy hy' hy''
  exact ⟨hy,le_of_lt hy',le_of_lt hy''⟩

end ANNS.Carleman
