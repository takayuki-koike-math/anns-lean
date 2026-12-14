module

public import ANNS.ChapterI.CarlemanGerms

/-! # A squared Euclidean distance in sup-norm coordinates, with an explicit noncritical separator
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

def rho (c y : X n) := size (y-c)

theorem rho_continuous : Continuous (fun p : X n × X n ↦ rho p.1 p.2) :=
  continuous_size.comp (continuous_snd.sub continuous_fst)

theorem rho_smooth (c : X n) : ContDiff ℝ ∞ (rho c) := by
  unfold rho size
  simp only [Pi.sub_apply]
  exact ContDiff.sum fun i _ ↦ ((contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) i).sub contDiff_const).pow 2

theorem d_coord (c : X n) (i j : Fin n) (x : X n) :
    d i (fun y ↦ y j - c j) x = if j = i then 1 else 0 := by
  have he : (fun y : X n ↦ y j) = (ContinuousLinearMap.proj j : X n →L[ℝ] ℝ) := rfl
  unfold d
  rw [fderiv_sub_const]
  change fderiv ℝ (fun y : X n ↦ y j) x _ = _
  rw [he,ContinuousLinearMap.fderiv]
  simp [Pi.single_apply,eq_comm]

theorem d_rho (c x : X n) (i : Fin n) : d i (rho c) x = 2*(x i - c i) := by
  let h := fun (j : Fin n) (y : X n) ↦ y j - c j
  have hs (j) : ContDiff ℝ ∞ (h j) := (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) j).sub contDiff_const
  have he : rho c = fun y ↦ ∑ j,h j y * h j y := by ext; simp [rho,size,h,pow_two]
  rw [he,d_sum i (fun j ↦ (hs j).mul (hs j))]
  have hd (j) : d i (h j) x = if j = i then 1 else 0 := d_coord c i j x
  simp only [fun j ↦ d_mul i (hs j) (hs j) x,hd,ite_mul,mul_ite,one_mul,mul_one,zero_mul,mul_zero,
    Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  unfold h
  ring

theorem rho_self (c : X n) : rho c c = 0 := by simp [rho,size]

theorem rho_guard {c y : X n} {r : ℝ} (hr : 0 < r) (h : rho c y < r^2) : dist y c < r := by
  rw [dist_pi_lt_iff hr]
  intro i
  have hi : (y i - c i)^2 ≤ rho c y := Finset.single_le_sum
    (f := fun j ↦ (y j - c j)^2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  rw [Real.dist_eq]
  exact lt_of_pow_lt_pow_left₀ 2 hr.le (by rw [sq_abs]; exact hi.trans_lt h)

end ANNS.Carleman
