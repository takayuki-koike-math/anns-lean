module

public import ANNS.ChapterI.CarlemanDivergence

/-! # Operations on divergence fields and compact support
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

def scale (u : Scalar n) (Y : Vec n) : Vec n := fun i x ↦ u x * Y i x

theorem div_scale (hu : ContDiff ℝ ∞ u) (hY : Smooth Y) (x : X n) :
    div (scale u Y) x = along Y u x + u x * div Y x := div_prod hY hu x

theorem smooth_scale (hu : ContDiff ℝ ∞ u) (hY : Smooth Y) : Smooth (scale u Y) :=
  fun i ↦ hu.mul (hY i)

theorem smooth_add (hY : Smooth Y) (hZ : Smooth Z) : Smooth (Y+Z) :=
  fun i ↦ (hY i).add (hZ i)

theorem div_add (hY : Smooth Y) (hZ : Smooth Z) (x : X n) :
    div (Y+Z) x = div Y x + div Z x := by
  unfold div
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ d_add i (hY i) (hZ i) x

theorem d_const_mul (i : Fin n) (r : ℝ) (hu : ContDiff ℝ ∞ u) (x : X n) :
    d i (fun y ↦ r * u y) x = r * d i u x := by
  rw [d_mul i (contDiff_const (c := r)) hu,d_const]
  simp

theorem d_congr (i : Fin n) (h : u =ᶠ[𝓝 x] v) : d i u x = d i v x := by
  unfold d
  rw [h.fderiv_eq]

theorem d_zero (i : Fin n) (h : u =ᶠ[𝓝 x] 0) : d i u =ᶠ[𝓝 x] 0 := by
  filter_upwards [eventually_eventually_nhds.mpr h] with y hy
  exact (d_congr i hy).trans (congrFun (d_const i 0) y)

theorem div_zero (h : ∀ i,Y i =ᶠ[𝓝 x] 0) : div Y x = 0 :=
  Finset.sum_eq_zero fun i _ ↦ (d_zero i (h i)).eq_of_nhds

theorem flux_zero (a : Mat n) (h : u =ᶠ[𝓝 x] 0) (i : Fin n) :
    flux a u i =ᶠ[𝓝 x] 0 := by
  filter_upwards [eventually_all.mpr (fun j ↦ d_zero j h)] with y hy
  change ∑ j,a i j y * dx u y j = 0
  exact Finset.sum_eq_zero fun j _ ↦ by rw [show dx u y j = 0 from hy j,mul_zero]

end ANNS.Carleman
