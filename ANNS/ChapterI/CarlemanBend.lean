module

public import ANNS.ChapterI.CarlemanForms

/-! # Convexify a defining function without changing its first derivative on the zero level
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

def bend (c : ℝ) (u : Scalar n) : Scalar n := fun y ↦ u y + (c/2)*(u y * u y)
def factor (c : ℝ) (u : Scalar n) : Scalar n := fun y ↦ 1 + c*u y

theorem bend_smooth (c : ℝ) (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (bend c u) :=
  hu.add (contDiff_const.mul (hu.mul hu))

theorem factor_smooth (c : ℝ) (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (factor c u) :=
  contDiff_const.add (contDiff_const.mul hu)

theorem d_factor (c : ℝ) (hu : ContDiff ℝ ∞ u) (x : X n) (i : Fin n) :
    d i (factor c u) x = c * d i u x := by
  unfold factor
  rw [d_add i contDiff_const ((contDiff_const (c := c)).mul hu),d_const,d_const_mul i c hu]
  simp

theorem d_bend (c : ℝ) (hu : ContDiff ℝ ∞ u) (x : X n) (i : Fin n) :
    d i (bend c u) x = factor c u x * d i u x := by
  unfold bend factor
  rw [d_add i hu ((contDiff_const (c := c/2)).mul (hu.mul hu)),
    d_const_mul i (c/2) (hu.mul hu),d_mul i hu hu]
  ring

theorem flux_bend (a : Mat n) (c : ℝ) (hu : ContDiff ℝ ∞ u) :
    flux a (bend c u) = scale (factor c u) (flux a u) := by
  funext i y
  simp only [flux,act,dx,d_bend c hu,scale,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem energy_bend (a : Mat n) (c : ℝ) (hu : ContDiff ℝ ∞ u) :
    energy a (bend c u) = fun y ↦ (factor c u y * factor c u y) * energy a u y := by
  funext y
  unfold energy
  rw [flux_bend a c hu]
  simp only [along,d_bend c hu,scale,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem d_flux_bend (ha : Regular a) (c : ℝ) (hu : ContDiff ℝ ∞ u)
    (hx : u x = 0) (i j : Fin n) :
    d i (flux a (bend c u) j) x = c * d i u x * flux a u j x + d i (flux a u j) x := by
  rw [flux_bend a c hu]
  unfold scale
  rw [d_mul i (factor_smooth c hu) (flux_smooth ha hu j),d_factor c hu]
  simp [factor,hx]

theorem d_energy_bend (ha : Regular a) (c : ℝ) (hu : ContDiff ℝ ∞ u)
    (hx : u x = 0) (i : Fin n) :
    d i (energy a (bend c u)) x = 2*c*d i u x * energy a u x + d i (energy a u) x := by
  have hf := factor_smooth c hu
  have he : ContDiff ℝ ∞ (energy a u) := along_smooth (flux_smooth ha hu) hu
  rw [energy_bend a c hu,d_mul i (hf.mul hf) he,d_mul i hf hf,d_factor c hu]
  simp only [factor,hx,mul_zero,add_zero]
  ring

end ANNS.Carleman
