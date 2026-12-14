module

public import ANNS.ChapterI.CarlemanDivergence

/-! # The derivative of a variable quadratic energy, including the variation of the principal coefficients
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

def variation (a : Mat n) (x z : X n) (i : Fin n) :=
  ∑ j,∑ k,d i (a j k) x * z k * z j

theorem d_flux (ha : Regular a) (hu : ContDiff ℝ ∞ u) (x : X n) (i j : Fin n) :
    d i (flux a u j) x =
      ∑ k,(d i (a j k) x * d k u x + a j k x * d i (d k u) x) :=
  d_along (ha.1 j) hu x i

theorem d_energy (ha : Regular a) (hu : ContDiff ℝ ∞ u) (x : X n) (i : Fin n) :
    d i (energy a u) x = variation a x (dx u x) i +
      2 * ∑ j,flux a u j x * d i (d j u) x := by
  unfold energy
  rw [d_along (flux_smooth ha hu) hu,Finset.sum_add_distrib]
  have he : ∑ j,d i (flux a u j) x * d j u x =
      variation a x (dx u x) i + ∑ j,flux a u j x * d i (d j u) x := by
    simp only [d_flux ha hu,Finset.sum_mul,add_mul,Finset.sum_add_distrib]
    unfold variation dx
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ by
      unfold flux act dx
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [ha.2 k j]; ring
  rw [he]
  ring

end ANNS.Carleman
