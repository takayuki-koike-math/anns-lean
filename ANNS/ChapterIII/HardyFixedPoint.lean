module

public import ANNS.ChapterIII.HardyCompletion
public import Mathlib.Tactic.Linarith

/-! # ANNS III.1.28. The fixed point argument on a Banach space -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

namespace ANNS.ChapterIII.Hardy

open Filter Set Metric
open scoped Topology NNReal Classical

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {V : Type} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  (Q M B : V →L[𝕜] V) (g : V)

/-- The quotient equation for division by a small perturbation of M. -/
def quotientStep (x : V) := Q g + Q (B x)

theorem quotientStep_iff (hM : ∀ x, Q (M x) = x) (x : V) :
    quotientStep Q B g x = x ↔ Q (g - (M x - B x)) = 0 := by
  rw [map_sub,map_sub,hM,sub_eq_zero,eq_sub_iff_add_eq,quotientStep]

theorem quotient_contraction {κ : ℝ≥0} (hκ : κ < 1)
    (hB : ∀ x : V, ‖Q (B x)‖ ≤ (κ : ℝ) * ‖x‖) :
    ContractingWith κ (quotientStep Q B g) := by
  refine ⟨hκ,LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [quotientStep,quotientStep,dist_add_left,dist_eq_norm,dist_eq_norm,← map_sub,← map_sub]
  exact hB _

theorem division_fixed_point [CompleteSpace V] (hM : ∀ x, Q (M x) = x)
    {κ : ℝ≥0} (hκ : κ < 1) (hB : ∀ x : V, ‖Q (B x)‖ ≤ (κ : ℝ) * ‖x‖) :
    ∃ x, Q (g - (M x - B x)) = 0 ∧
      (∀ y, Q (g - (M y - B y)) = 0 → y = x) ∧
      (∀ y, Tendsto (fun k : ℕ ↦ (quotientStep Q B g)^[k] y) atTop (𝓝 x)) ∧
      ‖x‖ ≤ ‖Q g‖ / (1 - (κ : ℝ)) := by
  obtain ⟨x,hx,hu,ht⟩ := ANNS.ChapterI.theorem_3_8 _
    (quotient_contraction Q B g hκ hB)
  refine ⟨x,(quotientStep_iff Q M B g hM x).mp hx,
    fun y hy ↦ hu y ((quotientStep_iff Q M B g hM y).mpr hy),ht,?_⟩
  have hi := norm_add_le (Q g) (Q (B x))
  change Q g + Q (B x) = x at hx
  rw [hx] at hi
  have hp : (κ : ℝ) < 1 := hκ
  rw [le_div_iff₀ (sub_pos.mpr hp)]
  nlinarith [hB x]

end ANNS.ChapterIII.Hardy
