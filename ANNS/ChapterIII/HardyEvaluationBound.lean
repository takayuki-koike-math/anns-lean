module

public import ANNS.ChapterIII.HardyBlockBound

/-! # ANNS III.1.27, formula (130). The exact constant for polynomial truncations -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

namespace ANNS.ChapterIII.Hardy

open Filter Set Metric
open scoped Topology NNReal Classical
open MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate Pointwise
variable {ι : Type} [Fintype ι]

variable [Nonempty ι] {r ρ : ℝ}

/-- Square of the evaluation constant displayed on p.378. -/
def evalBoundSq (ι : Type) [Fintype ι] (r ρ : ℝ) :=
  (1 / (1 - ρ^2 / r^2)^Fintype.card ι) / sphereArea ι r

theorem evalBoundSq_pos (hρ : 0 ≤ ρ) (hr : ρ < r) : 0 < evalBoundSq ι r ρ := by
  have hp := hρ.trans_lt hr
  have hs := sphereArea_pos (ι := ι) hp
  have hi : 0 < 1 - ρ^2 / r^2 :=
    sub_pos.mpr ((div_lt_one (by positivity : 0 < r^2)).mpr (by nlinarith))
  unfold evalBoundSq
  positivity

theorem evalBoundSq_eq (ι : Type) [Fintype ι] [Nonempty ι] (r ρ : ℝ) :
    evalBoundSq ι r ρ =
      (Fintype.card ι - 1).factorial /
        (2 * Real.pi ^ Fintype.card ι * r ^ (2 * Fintype.card ι - 1)) *
      ((1 - ρ^2/r^2)^Fintype.card ι)⁻¹ := by
  rw [evalBoundSq,sphereArea_eq]
  simp only [div_eq_mul_inv,mul_inv,inv_inv,one_mul]
  ring

theorem truncation_bound (c : (ι → ℕ) → ℂ) (K : Finset ℕ)
    (hρ : 0 ≤ ρ) (hr : ρ < r) {v : W ι} (hv : ‖v‖ ≤ ρ) :
    ‖truncation c K v‖ ^ 2 ≤ energy r (truncation c K) * evalBoundSq ι r ρ := by
  have hp := hρ.trans_lt hr
  have hs := sphereArea_pos (ι := ι) hp
  have hi : ρ^2 / r^2 < 1 := (div_lt_one (by positivity : 0 < r^2)).mpr (by nlinarith)
  let M (k : ℕ) := (indices ι k).card * (ρ^2 / r^2)^k / sphereArea ι r
  have hm (k : ℕ) : 0 ≤ M k := by unfold M; positivity
  have ht : HasSum M (evalBoundSq ι r ρ) :=
    (sum_dimensions ι (by positivity) hi).div_const _
  have hM := (ht.summable.sum_le_tsum K (fun k _ ↦ hm k)).trans_eq ht.tsum_eq
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hM (energy_nonneg hp.le _))
  rw [truncation_energy]
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2) ?_
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ ↦ energy_nonneg hp.le _)
    (fun k _ ↦ hm k)
  intro k _
  apply (block_bound c hp k v).trans
  apply mul_le_mul_of_nonneg_left _ (energy_nonneg hp.le _)
  unfold M
  gcongr

end ANNS.ChapterIII.Hardy
