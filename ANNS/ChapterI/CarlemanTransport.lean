module

public import ANNS.ChapterI.CarlemanEnergyGradient

/-! # Cancellation of mixed second derivatives in the Rellich multiplier identity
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

def shear (a : Mat n) (Y : Vec n) (x z : X n) :=
  ∑ i,act a x z i * ∑ j,d i (Y j) x * z j

def drift (a : Mat n) (Y : Vec n) (x z : X n) :=
  ∑ i,Y i x * variation a x z i

theorem transport (ha : Regular a) (hY : Smooth Y) (hu : ContDiff ℝ ∞ u) (x : X n) :
    2 * along (flux a u) (along Y u) x - along Y (energy a u) x =
      2 * shear a Y x (dx u x) - drift a Y x (dx u x) := by
  have e₁ : along (flux a u) (along Y u) x = shear a Y x (dx u x) +
      ∑ i,∑ j,flux a u i x * (Y j x * d i (d j u) x) := by
    change ∑ i,flux a u i x * d i (along Y u) x = _
    unfold shear
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [d_along hY hu,Finset.sum_add_distrib,mul_add,← Finset.mul_sum]
    rfl
  have e₂ : along Y (energy a u) x = drift a Y x (dx u x) +
      2 * ∑ i,∑ j,flux a u i x * (Y j x * d i (d j u) x) := by
    unfold along drift
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun i j ↦ flux a u i x * (Y j x * d i (d j u) x))]
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [d_energy ha hu,mul_add,← mul_assoc,mul_comm (Y j x) 2,mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by rw [d_comm hu i j]; ring
  rw [e₁,e₂]
  ring

end ANNS.Carleman
