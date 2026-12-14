module

public import ANNS.ChapterI.CarlemanPropagation
public import ANNS.ChapterI.AronszajnBall

/-! # Taking real components in a finite-dimensional target of a coupled system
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


def proj (j : ι) : F →L[ℝ] ℝ := (ContinuousLinearMap.proj j).comp e.toContinuousLinearMap

def parts (g : X n → F) (j : ι) : Scalar n := fun y ↦ proj e j (g y)

omit [Fintype ι]

theorem parts_smooth (hg : ContDiff ℝ ∞ g) (j : ι) : ContDiff ℝ ∞ (parts e g j) :=
  (proj e j).contDiff.comp hg

theorem d_parts (hg : ContDiff ℝ ∞ g) (j : ι) (x : X n) (i : Fin n) :
    d i (parts e g j) x = proj e j (fderiv ℝ g x (Pi.basisFun ℝ (Fin n) i)) := by
  unfold d
  change fderiv ℝ (proj e j ∘ g) x _ = _
  rw [fderiv_comp _ (proj e j).differentiableAt (hg.differentiable (by simp) x),
    ContinuousLinearMap.fderiv]
  rfl

theorem dd_parts (hg : ContDiff ℝ ∞ g) (j : ι) (x : X n) (i k : Fin n) :
    d i (d k (parts e g j)) x = proj e j (fderiv ℝ (fderiv ℝ g) x
      (Pi.basisFun ℝ (Fin n) i) (Pi.basisFun ℝ (Fin n) k)) := by
  let b := Pi.basisFun ℝ (Fin n)
  let w := fun y ↦ fderiv ℝ g y (b k)
  have hf := hg.fderiv_right (m := ∞) (by simp)
  have hw : ContDiff ℝ ∞ w := hf.clm_apply contDiff_const
  have he : d k (parts e g j) = parts e w j := funext fun y ↦ d_parts e hg j y k
  rw [he,d_parts e hw]
  unfold w
  rw [fderiv_clm_apply (hf.differentiable (by simp) x) (differentiableAt_const _)]
  simp [b]

theorem op_parts (ha : Regular a) (hg : ContDiff ℝ ∞ g) (j : ι) (x : X n) :
    op a (parts e g j) x =
      (∑ i,∑ k,d i (a i k) x * d k (parts e g j) x) +
      proj e j (UniqueContinuation.principal (Pi.basisFun ℝ (Fin n))
        (fun y i k ↦ a i k y) g x) := by
  unfold op div UniqueContinuation.principal
  simp only [map_sum,map_smul,smul_eq_mul,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [d_flux ha (parts_smooth e hg j)]
  simp only [dd_parts e hg]

end ANNS.Carleman
