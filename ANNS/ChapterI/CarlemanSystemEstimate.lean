module

public import ANNS.ChapterI.CarlemanEstimate

/-! # Pointwise estimate for a finite coupled system on the support of the localized field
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

def Inequality (a : Mat n) (f : ι → Scalar n) (K : ℝ) (x : X n) : Prop :=
  (∑ j,(op a (f j) x)^2) ≤ K * ∑ j,cost 1 (f j) x

def currentDiv (a : Mat n) (φ : Scalar n) (H s τ : ℝ) (u : Scalar n) :=
  div (boundary a φ H τ (lift φ s τ u))

theorem absorption {R W J Y Q : ℝ} (h₀ : 0 ≤ R) (hj : 0 ≤ J)
    (ht : 1 ≤ τ) (ht' : K*B+B ≤ τ) (hk : 0 ≤ K) (hb : 0 < B)
    (hq : Q ≤ J) (he : 2*τ*(Y+J) ≤ W*R+B*J)
    (hr : W ≤ 1 ∨ W*R ≤ K*B*J) :
    τ * (Q+2*Y) ≤ R := by
  have h₁ := mul_le_mul_of_nonneg_left hq (show 0 ≤ τ by linarith)
  have h₂ := mul_le_mul_of_nonneg_right ht' hj
  rcases hr with h|h
  · linarith only [h₁,h₂,he,mul_le_mul_of_nonneg_right h h₀,
      mul_nonneg (mul_nonneg hk hb.le) hj]
  · linarith only [h₁,h₂,he,h,h₀]

theorem coupled_estimate (ha : Regular a) (hp : ContDiff ℝ ∞ φ) (hf : ∀ j,ContDiff ℝ ∞ (f j))
    (hG : Good a φ H B x) (hb : 0 < B) (ht : 1 ≤ τ) (ht' : K*B+B ≤ τ) (hk : 0 ≤ K)
    (h : 0 < φ x + s → Inequality a f K x) :
    τ * ((∑ j,quantity φ s (f j) x) + 2 * ∑ j,currentDiv a φ H s τ (f j) x) ≤
      ∑ j,(op a (f j) x)^2 := by
  let J := fun j ↦ cost τ (lift φ s τ (f j)) x
  have he := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦
    main_estimate ha hp (hf j) hG hb s ht _ rfl
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at he
  apply absorption (J := ∑ j,J j) (W := weight φ s τ x ^ 2)
    (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))
    (Finset.sum_nonneg (fun _ _ ↦ cost_nonneg _ _ _)) ht ht' hk hb
    (Finset.sum_le_sum (fun j _ ↦ quantity_le φ s (f j) x ht)) he
  rcases le_or_gt (φ x + s) 0 with hl|hl
  · left
    exact pow_le_one₀ (Real.exp_pos _).le
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by linarith) hl))
  · right
    refine (mul_le_mul_of_nonneg_left (h hl) (sq_nonneg _)).trans ?_
    rw [mul_left_comm, mul_assoc K]
    apply mul_le_mul_of_nonneg_left _ hk
    rw [Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ (cost_lift hp (hf j) s ht x).trans
      (mul_le_mul_of_nonneg_right hG.2.2 (cost_nonneg _ _ _))

end ANNS.Carleman
