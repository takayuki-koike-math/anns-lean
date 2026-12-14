module

public import ANNS.ChapterI.CarlemanMultiplier

/-! # Exponential conjugation of the real scalar divergence operator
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

def weight (φ : Scalar n) (s τ : ℝ) : Scalar n := fun x ↦ Real.exp (τ * (φ x + s))
def lift (φ : Scalar n) (s τ : ℝ) (u : Scalar n) : Scalar n :=
  fun x ↦ weight φ s τ x * u x

theorem weight_smooth (hp : ContDiff ℝ ∞ φ) (s τ : ℝ) : ContDiff ℝ ∞ (weight φ s τ) :=
  (contDiff_const.mul (hp.add contDiff_const)).exp

theorem lift_smooth (hp : ContDiff ℝ ∞ φ) (s τ : ℝ) (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (lift φ s τ u) := (weight_smooth hp s τ).mul hu

theorem d_weight (hp : ContDiff ℝ ∞ φ) (s τ : ℝ) (x : X n) (i : Fin n) :
    d i (weight φ s τ) x = τ * weight φ s τ x * d i φ x := by
  let g := fun y ↦ τ * (φ y + s)
  have hg : ContDiff ℝ ∞ g := contDiff_const.mul (hp.add contDiff_const)
  have he : d i (weight φ s τ) x = Real.exp (g x) * d i g x := by
    have h := ((Real.hasDerivAt_exp (g x)).comp_hasFDerivAt x
      ((hg.differentiable (by simp) x).hasFDerivAt)).fderiv
    unfold d
    change fderiv ℝ (Real.exp ∘ g) x _ = _
    rw [h]
    rfl
  rw [he]
  unfold g
  rw [d_const_mul i τ (hp.add contDiff_const),d_add i hp contDiff_const,d_const]
  simp only [weight,Pi.zero_apply,add_zero]
  ring

theorem d_lift (hp : ContDiff ℝ ∞ φ) (s τ : ℝ) (hu : ContDiff ℝ ∞ u)
    (x : X n) (i : Fin n) :
    d i (lift φ s τ u) x = weight φ s τ x * d i u x + τ * lift φ s τ u x * d i φ x := by
  unfold lift
  rw [d_mul i (weight_smooth hp s τ) hu,d_weight hp]
  ring

theorem flux_lift (a : Mat n) (hp : ContDiff ℝ ∞ φ) (s τ : ℝ) (hu : ContDiff ℝ ∞ u) :
    flux a (lift φ s τ u) = scale (weight φ s τ) (flux a u) +
      scale (fun y ↦ τ * lift φ s τ u y) (flux a φ) := by
  funext i y
  simp only [flux,act,dx,d_lift hp s τ hu,Pi.add_apply,scale,Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem along_weight (Z : Vec n) (hp : ContDiff ℝ ∞ φ) (s τ : ℝ) (x : X n) :
    along Z (weight φ s τ) x = τ * weight φ s τ x * along Z φ x := by
  unfold along
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [d_weight hp]; ring

end ANNS.Carleman
