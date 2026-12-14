module

public import ANNS.ChapterI.CarlemanVanishing
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Localizing the coupled differential inequality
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
variable {ι : Type*} [Fintype ι] {f : ι → Scalar n} {K H B s τ : ℝ}

def ZeroNear (f : ι → Scalar n) (x : X n) := ∀ᶠ y in 𝓝 x,∀ i,f i y = 0

omit [Fintype ι] in
theorem open_zero (f : ι → Scalar n) : IsOpen {x | ZeroNear f x} :=
  isOpen_iff_mem_nhds.mpr fun _ h ↦ eventually_eventually_nhds.mpr h

theorem d_local (i : Fin n) (h : u =ᶠ[𝓝 x] v) : d i u =ᶠ[𝓝 x] d i v :=
  (eventually_eventually_nhds.mpr h).mono fun _ hy ↦ d_congr i hy

theorem op_congr {b : Mat n} (ha : ∀ i j,a i j =ᶠ[𝓝 x] b i j)
    (h : u =ᶠ[𝓝 x] v) : op a u x = op b v x := by
  unfold op div
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  apply d_congr
  filter_upwards [eventually_all.mpr (ha i),eventually_all.mpr (fun j ↦ d_local j h)] with y hy hy'
  simp only [flux,act,dx,hy,hy']

theorem inequality_congr {b : Mat n} {g : ι → Scalar n} (h : Inequality a f K x)
    (ha : ∀ i j,a i j =ᶠ[𝓝 x] b i j) (hf : ∀ j,f j =ᶠ[𝓝 x] g j) :
    Inequality b g K x := by
  have he (j) : dx (f j) x = dx (g j) x := funext fun i ↦ d_congr i (hf j)
  unfold Inequality cost at *
  simpa only [fun j ↦ op_congr ha (hf j),he,fun j ↦ (hf j).eq_of_nhds] using h

theorem cut_smooth (p : Scalar n) (hp : ContDiff ℝ ∞ p)
    (hu : ∀ y ∈ tsupport p,ContDiffAt ℝ ∞ u y) : ContDiff ℝ ∞ (p*u) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases h : y ∈ tsupport p
  · exact hp.contDiffAt.mul (hu y h)
  · refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with z hz
    simp [hz]

theorem cut_congr {p : Scalar n} (h : p =ᶠ[𝓝 x] 1) (u : Scalar n) : u =ᶠ[𝓝 x] p*u := by
  filter_upwards [h] with y hy
  simp [hy]

theorem cut_zero {p : Scalar n} (h : p =ᶠ[𝓝 x] 0 ∨ u =ᶠ[𝓝 x] 0) : p*u =ᶠ[𝓝 x] 0 := by
  rcases h with h|h <;> filter_upwards [h] with y hy <;> simp [hy]

end ANNS.Carleman
