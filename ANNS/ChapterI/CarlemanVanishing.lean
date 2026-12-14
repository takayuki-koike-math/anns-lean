module

public import ANNS.ChapterI.CarlemanSystemEstimate
public import ANNS.ChapterI.CarlemanIntegralLimit

/-! # Vanishing on the positive side under the Carleman hypotheses

The inequality on the coupled system is only used on the positive side. Elsewhere the square of the localized source, independent of the parameter, bounds the error.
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

theorem vanish_positive (ha : Regular a) (hp : ContDiff ℝ ∞ φ)
    (hf : ∀ j,ContDiff ℝ ∞ (f j)) (hc : ∀ j,HasCompactSupport (f j))
    (hb : 0 < B) (hk : 0 ≤ K)
    (h : ∀ y,(∀ j,f j =ᶠ[𝓝 y] 0) ∨ (Good a φ H B y ∧ (0 < φ y + s → Inequality a f K y))) :
    ∀ y,0 < φ y + s → ∀ j,f j y = 0 := by
  let Q := fun y ↦ ∑ j,quantity φ s (f j) y
  let R := fun y ↦ ∑ j,(op a (f j) y)^2
  let Y := fun τ y ↦ ∑ j,currentDiv a φ H s τ (f j) y
  have hq (j) : Continuous (quantity φ s (f j)) :=
    (continuous_const.min (continuous_const.max (hp.continuous.add continuous_const))).mul
      ((hf j).continuous.pow 2)
  have hQ : Integrable Q := by
    refine integrable_finsetSum _ fun j _ ↦ (hq j).integrable_of_hasCompactSupport ?_
    exact ((hc j).comp_left (g := fun t : ℝ ↦ t^2) (by simp)).mul_left
  have hR : Integrable R := by
    refine integrable_finsetSum _ fun j _ ↦ ?_
    have h : Continuous (fun y ↦ (op a (f j) y)^2) :=
      (continuous_id.pow 2).comp (div_smooth (flux_smooth ha (hf j))).continuous
    exact h.integrable_of_hasCompactSupport
      ((op_compact a (hc j)).comp_left (g := fun t : ℝ ↦ t^2) (by simp))
  have hY (τ : ℝ) : Integrable (Y τ) ∧ (∫ y,Y τ y) = 0 := by
    have he (j) : Integrable (currentDiv a φ H s τ (f j)) ∧
        (∫ y,currentDiv a φ H s τ (f j) y) = 0 :=
      integral_div (boundary_smooth ha hp H s τ (hf j)) (boundary_compact a φ H s τ (hc j))
    have hi (j) (_ : j ∈ Finset.univ) := (he j).1
    unfold Y
    exact ⟨integrable_finsetSum _ hi,by rw [integral_finsetSum _ hi]; simp [(fun j ↦ (he j).2)]⟩
  have hz : Q = 0 := by
    refine integral_limit (continuous_finsetSum _ (fun j _ ↦ hq j))
      (fun _ ↦ Finset.sum_nonneg (fun _ _ ↦ quantity_nonneg _ _ _ _)) hQ hR hY (K*B+B) ?_
    intro τ ht ht' y
    rcases h y with h₀|⟨hg,hs⟩
    · have he (j) : currentDiv a φ H s τ (f j) y = 0 :=
        div_zero (boundary_zero a φ H τ (lift_zero φ s τ (h₀ j)))
      have hz' (j) : f j y = 0 := (h₀ j).eq_of_nhds
      simp [Q,R,Y,quantity,he,hz',fun j ↦ op_zero a (h₀ j)]
    · exact coupled_estimate ha hp hf hg hb ht ht' hk hs
  intro y hy j
  have hle : quantity φ s (f j) y ≤ Q y :=
    Finset.single_le_sum (f := fun i ↦ quantity φ s (f i) y)
      (fun _ _ ↦ quantity_nonneg _ _ _ _) (Finset.mem_univ _)
  rw [hz,Pi.zero_apply] at hle
  by_contra hne
  exact hle.not_gt (mul_pos (lt_min zero_lt_one (lt_max_of_lt_right hy)) (sq_pos_of_ne_zero hne))

end ANNS.Carleman
