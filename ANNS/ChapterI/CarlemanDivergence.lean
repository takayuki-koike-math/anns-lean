module

public import ANNS.ChapterI.CarlemanPartials

/-! # Symmetric divergence-form operators and their real quadratic forms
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

def dx (u : Scalar n) (x : X n) : X n := fun i ↦ d i u x
def act (a : Mat n) (x z : X n) : X n := fun i ↦ ∑ j,a i j x * z j
def q (a : Mat n) (x z : X n) : ℝ := ∑ i,act a x z i * z i
def flux (a : Mat n) (u : Scalar n) : Vec n := fun i x ↦ act a x (dx u x) i
def div (Y : Vec n) : Scalar n := fun x ↦ ∑ i,d i (Y i) x
def along (Y : Vec n) (u : Scalar n) : Scalar n := fun x ↦ ∑ i,Y i x * d i u x
def op (a : Mat n) (u : Scalar n) := div (flux a u)
def energy (a : Mat n) (u : Scalar n) := along (flux a u) u

theorem energy_eq (a : Mat n) (u : Scalar n) (x : X n) :
    energy a u x = q a x (dx u x) := rfl

theorem flux_smooth (ha : Regular a) (hu : ContDiff ℝ ∞ u) : Smooth (flux a u) :=
  fun i ↦ show ContDiff ℝ ∞ (fun y ↦ ∑ j,a i j y * d j u y) from
    ContDiff.sum (fun j _ ↦ (ha.1 i j).mul (d_smooth j hu))

theorem div_smooth (hY : Smooth Y) : ContDiff ℝ ∞ (div Y) :=
  ContDiff.sum (fun i _ ↦ d_smooth i (hY i))

theorem along_smooth (hY : Smooth Y) (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (along Y u) :=
  ContDiff.sum (fun i _ ↦ (hY i).mul (d_smooth i hu))

theorem along_flip (ha : Regular a) (x : X n) :
    along (flux a u) v x = along (flux a v) u x := by
  unfold along flux act dx
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [ha.2 j i]; ring

theorem div_prod (hY : Smooth Y) (hu : ContDiff ℝ ∞ u) (x : X n) :
    div (fun i y ↦ u y * Y i y) x = along Y u x + u x * div Y x := by
  unfold div along
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [d_mul i hu (hY i),mul_comm (d i u x)]

theorem d_along (hY : Smooth Y) (hu : ContDiff ℝ ∞ u) (x : X n) (i : Fin n) :
    d i (along Y u) x = ∑ j,(d i (Y j) x * d j u x + Y j x * d i (d j u) x) := by
  unfold along
  rw [d_sum i (fun j ↦ (hY j).mul (d_smooth j hu))]
  exact Finset.sum_congr rfl fun j _ ↦ d_mul i (hY j) (d_smooth j hu) x

end ANNS.Carleman
