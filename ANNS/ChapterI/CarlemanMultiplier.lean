module

public import ANNS.ChapterI.CarlemanTransport
public import ANNS.ChapterI.CarlemanFluxRules

/-! # First and zeroth order terms in the weighted Rellich identity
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

def test (Y : Vec n) (H : ℝ) (u : Scalar n) : Scalar n :=
  fun x ↦ (-2) * along Y u x + (-H) * u x

def gradForm (a : Mat n) (Y : Vec n) (H : ℝ) (x z : X n) : ℝ :=
  2 * shear a Y x z - drift a Y x z + (H - div Y x) * q a x z

def mass (Y : Vec n) (C : Scalar n) (H : ℝ) (x : X n) : ℝ :=
  along Y C x + (div Y x - H) * C x

theorem test_smooth (hY : Smooth Y) (H : ℝ) (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (test Y H u) :=
  (contDiff_const.mul (along_smooth hY hu)).add (contDiff_const.mul hu)

theorem along_linear (Z : Vec n) (s t : ℝ) (hu : ContDiff ℝ ∞ u)
    (hv : ContDiff ℝ ∞ v) (x : X n) :
    along Z (fun y ↦ s*u y + t*v y) x = s * along Z u x + t * along Z v x := by
  unfold along
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [d_add i ((contDiff_const (c := s)).mul hu) ((contDiff_const (c := t)).mul hv),
    d_const_mul i s hu,d_const_mul i t hv]
  ring

theorem along_mul (Z : Vec n) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (x : X n) :
    along Z (fun y ↦ u y * v y) x = along Z u x * v x + u x * along Z v x := by
  unfold along
  rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [d_mul i hu hv]; ring

def current (a : Mat n) (Y : Vec n) (C : Scalar n) (H τ : ℝ) (u : Scalar n) : Vec n :=
  scale (test Y H u) (flux a u) +
    scale (fun x ↦ 1 * energy a u x + (-(τ^2)) * (C x * (u x * u x))) Y

variable {C : Scalar n}

theorem current_smooth (ha : Regular a) (hY : Smooth Y) (hC : ContDiff ℝ ∞ C)
    (H τ : ℝ) (hu : ContDiff ℝ ∞ u) : Smooth (current a Y C H τ u) :=
  smooth_add (smooth_scale (test_smooth hY H hu) (flux_smooth ha hu))
    (smooth_scale ((contDiff_const.mul (along_smooth (flux_smooth ha hu) hu)).add
      (contDiff_const.mul (hC.mul (hu.mul hu)))) hY)

theorem multiplier (ha : Regular a) (hY : Smooth Y) (hC : ContDiff ℝ ∞ C)
    (H τ : ℝ) (hu : ContDiff ℝ ∞ u) (x : X n) :
    (op a u x + τ^2 * C x * u x) * test Y H u x =
      div (current a Y C H τ u) x + gradForm a Y H x (dx u x) +
        τ^2 * mass Y C H x * (u x)^2 := by
  have hf := flux_smooth ha hu
  have he : ContDiff ℝ ∞ (energy a u) := along_smooth hf hu
  have hw := hC.mul (hu.mul hu)
  have ht := test_smooth hY H hu
  have hk := ((contDiff_const (c := (1 : ℝ))).mul he).add
    ((contDiff_const (c := -(τ^2))).mul hw)
  unfold current
  rw [div_add (smooth_scale ht hf) (smooth_scale hk hY),div_scale ht hf,div_scale hk hY,
    along_linear Y _ _ he hw,along_mul Y hC (hu.mul hu),along_mul Y hu hu]
  have hh := transport ha hY hu x
  have h₁ : along (flux a u) u x = q a x (dx u x) := rfl
  unfold test gradForm mass op
  rw [along_linear _ _ _ (along_smooth hY hu) hu,h₁,energy_eq]
  linear_combination hh

end ANNS.Carleman
