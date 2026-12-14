module

public import ANNS.ChapterI.CarlemanConjugation

/-! # The square completion and the pointwise Carleman inequality before integration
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

theorem along_scale_const (Y : Vec n) (τ : ℝ) (hu : ContDiff ℝ ∞ u) (x : X n) :
    along Y (fun y ↦ τ * u y) x = τ * along Y u x := by
  unfold along
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [d_const_mul i τ hu]; ring

theorem conjugate_op (ha : Regular a) (hp : ContDiff ℝ ∞ φ) (s τ H : ℝ)
    (hu : ContDiff ℝ ∞ u) (x : X n) :
    weight φ s τ x * op a u x =
      (op a (lift φ s τ u) x + τ^2 * energy a φ x * lift φ s τ u x) +
      τ * test (flux a φ) H (lift φ s τ u) x +
      τ * (H - div (flux a φ) x) * lift φ s τ u x := by
  have hw := weight_smooth hp s τ
  have ht := lift_smooth hp s τ hu
  have hy := flux_smooth ha hp
  have hf := flux_smooth ha hu
  have hc := (contDiff_const (c := τ)).mul ht
  have he : along (flux a φ) (lift φ s τ u) x =
      τ * weight φ s τ x * energy a φ x * u x + weight φ s τ x * along (flux a φ) u x := by
    unfold lift energy
    rw [along_mul _ hw hu,along_weight _ hp]
  unfold op test
  rw [flux_lift a hp s τ hu,div_add (smooth_scale hw hf) (smooth_scale hc hy),
    div_scale hw hf,div_scale hc hy,along_scale_const _ _ ht,along_weight _ hp,
    along_flip ha (u := u) (v := φ),he]
  unfold lift
  ring

theorem squares {R S T w τ B H W G F : ℝ}
    (hr : R = S + τ*T + τ*(H-B)*w) (ht : S*T = W + G + τ^2*F*w^2) :
    2*τ*(W + G + τ^2*F*w^2) ≤ R^2 + τ^2*(H-B)^2*w^2 := by
  rw [hr,← ht]
  linarith only [sq_nonneg (S + τ*(H-B)*w),sq_nonneg (τ*T + τ*(H-B)*w)]

def boundary (a : Mat n) (φ : Scalar n) (H τ : ℝ) (v : Scalar n) : Vec n :=
  current a (flux a φ) (energy a φ) H τ v

theorem pointwise (ha : Regular a) (hp : ContDiff ℝ ∞ φ) (s τ H : ℝ)
    (hu : ContDiff ℝ ∞ u) (x : X n) (v : Scalar n) (hv : v = lift φ s τ u) :
    2*τ*(div (boundary a φ H τ v) x + gradForm a (flux a φ) H x (dx v x) +
      τ^2 * mass (flux a φ) (energy a φ) H x * (v x)^2) ≤
      (weight φ s τ x * op a u x)^2 + τ^2 * (H - op a φ x)^2 * (v x)^2 := by
  subst v
  exact squares (conjugate_op ha hp s τ H hu x)
    (multiplier ha (flux_smooth ha hp) (along_smooth (flux_smooth ha hp) hp) H τ
      (lift_smooth hp s τ hu) x)

end ANNS.Carleman
