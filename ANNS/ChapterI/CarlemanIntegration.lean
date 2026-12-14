module

public import ANNS.ChapterI.CarlemanSupport

/-! # The Carleman current contributes no boundary term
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

theorem integral_d (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) (i : Fin n) :
    Integrable (d i u) ∧ (∫ x,d i u x) = 0 := by
  have hi : Integrable (d i u) := (d_smooth i hu).continuous.integrable_of_hasCompactSupport
    ((hc.fderiv ℝ).comp_left (g := fun g : X n →L[ℝ] ℝ ↦ g (Pi.basisFun ℝ (Fin n) i)) rfl)
  refine ⟨hi,?_⟩
  have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := u) (g := fun _ : X n ↦ (1:ℝ)) (v := Pi.basisFun ℝ (Fin n) i)
    (by simp only [mul_one]; exact hi) (by simp)
    (by simpa using hu.continuous.integrable_of_hasCompactSupport hc)
    (fun x _ ↦ hu.differentiable (by simp) x) (fun _ _ ↦ differentiableAt_const _)
  unfold d
  simpa using he.symm

theorem integral_div (hY : Smooth Y) (hc : ∀ i,HasCompactSupport (Y i)) :
    Integrable (div Y) ∧ (∫ x,div Y x) = 0 := by
  unfold div
  have he (i : Fin n) := integral_d (hY i) (hc i) i
  have hi (i : Fin n) (_ : i ∈ Finset.univ) := (he i).1
  exact ⟨integrable_finsetSum _ hi,by rw [integral_finsetSum _ hi]; simp [(fun i ↦ (he i).2)]⟩

end ANNS.Carleman
