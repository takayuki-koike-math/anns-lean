module

public import ANNS.ChapterI.CarlemanComponents
public import ANNS.ChapterI.CarlemanJetSize

/-! # Norm estimates for the full vector jet in terms of real components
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
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : F ≃L[ℝ] (ι → ℝ)) {g : X n → F}


theorem norm_inverse {z : F} {R : ℝ} (hr : 0 ≤ R) (h : ∀ j,|proj e j z| ≤ R) :
    ‖z‖ ≤ ‖e.symm.toContinuousLinearMap‖ * R := by
  have he : ‖e z‖ ≤ R := (pi_norm_le_iff_of_nonneg hr).mpr fun i ↦ by
    rw [Real.norm_eq_abs]; exact h i
  have h' := (e.symm.toContinuousLinearMap.le_opNorm (e z)).trans
    (mul_le_mul_of_nonneg_left he (norm_nonneg _))
  simpa using h'

theorem column_bound (L : X n →L[ℝ] F) {R : ℝ} (hr : 0 ≤ R)
    (h : ∀ i,‖L (Pi.basisFun ℝ (Fin n) i)‖ ≤ R) :
    ‖L‖ ≤ n * R := by
  apply L.opNorm_le_bound (by positivity)
  intro y
  let b := Pi.basisFun ℝ (Fin n)
  calc
    ‖L y‖ = ‖∑ i,y i • L (b i)‖ := by
      have he : ∑ i,y i • b i = y := by
        simpa only [b,Pi.basisFun_repr] using b.sum_repr y
      rw [← show L y = ∑ i,y i • L (b i) by
        simpa only [map_sum,map_smul] using (congrArg L he).symm]
    _ ≤ ∑ i,‖y i • L (b i)‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin n,‖y‖ * R := Finset.sum_le_sum fun i _ ↦ by
      rw [norm_smul]
      exact mul_le_mul (norm_le_pi_norm y i) (h i) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring

theorem jet_bound (hg : ContDiff ℝ ∞ g) (x : X n) :
    ‖g x‖ + ‖fderiv ℝ g x‖ ≤ ((1+n) * ‖e.symm.toContinuousLinearMap‖) * amplitude (parts e g) x := by
  have hp : 0 ≤ amplitude (parts e g) x := Real.sqrt_nonneg _
  have h := norm_inverse e hp (z := g x) (value_bound (parts e g) x)
  have h' := column_bound (fderiv ℝ g x)
    (R := ‖e.symm.toContinuousLinearMap‖ * amplitude (parts e g) x) (by positivity)
    (fun i ↦ norm_inverse e hp (fun j ↦ by rw [← d_parts e hg j x i]; exact partial_bound _ _ _ _))
  linarith

end ANNS.Carleman
