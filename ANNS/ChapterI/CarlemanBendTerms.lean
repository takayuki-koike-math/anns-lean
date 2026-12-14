module

public import ANNS.ChapterI.CarlemanBend

/-! # The extra gradient term is a square, and convexification raises the mass by twice the squared energy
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

theorem shear_bend (ha : Regular a) (c : ℝ) (hu : ContDiff ℝ ∞ u) (hx : u x = 0) (z : X n) :
    shear a (flux a (bend c u)) x z = shear a (flux a u) x z + c * (∑ i,flux a u i x * z i)^2 := by
  let t := ∑ i,flux a u i x * z i
  have he : ∑ i,act a x z i * d i u x = t := by
    simp only [t,flux,act,dx,Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [ha.2 j i]; ring
  have hs : c * (∑ i,flux a u i x * z i)^2 = ∑ i,act a x z i * (c * d i u x * t) := by
    calc
      _ = c * t * (∑ i,act a x z i * d i u x) := by rw [he]; change c * t^2 = _; ring
      _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hs]
  unfold shear
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← mul_add]
  congr 1
  unfold t
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [d_flux_bend ha c hu hx]; ring

theorem drift_bend (a : Mat n) (c : ℝ) (hu : ContDiff ℝ ∞ u) (hx : u x = 0) (z : X n) :
    drift a (flux a (bend c u)) x z = drift a (flux a u) x z := by
  simp [drift,flux_bend a c hu,scale,factor,hx]

theorem mass_bend (ha : Regular a) (c k : ℝ) (hu : ContDiff ℝ ∞ u) (hx : u x = 0) :
    mass (flux a (bend c u)) (energy a (bend c u)) (op a (bend c u) x + k) x =
      2*c*(energy a u x)^2 + along (flux a u) (energy a u) x - k * energy a u x := by
  have he : along (flux a (bend c u)) (energy a (bend c u)) x =
      2*c*energy a u x * (∑ i,flux a u i x * d i u x) + along (flux a u) (energy a u) x := by
    unfold along
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [d_energy_bend ha c hu hx,flux_bend a c hu]
    simp only [scale,factor,hx,mul_zero,add_zero,one_mul]
    ring
  rw [show (∑ i,flux a u i x * d i u x) = energy a u x from rfl] at he
  unfold mass op
  rw [he,energy_bend a c hu]
  simp only [factor,hx,mul_zero,add_zero,one_mul]
  ring

end ANNS.Carleman
