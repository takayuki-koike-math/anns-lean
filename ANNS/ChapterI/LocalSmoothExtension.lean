module

public import ANNS.Foundations
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # A local Ck map has a global Ck representative near a point

A smooth map of the ambient space into a small ball, equal to the identity
near its center, reduces the claim to mathlib's composition theorem.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Metric Filter Function
open scoped Topology ContDiff

namespace ANNS.LocalCalculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A globally Ck map agreeing with a given locally Ck map near the chosen point. -/
theorem exists_global_extension {n : ℕ∞} {f : E → F} {U : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ n f U) {x : E} (hx : x ∈ U) :
    ∃ g : E → F, ContDiff ℝ n g ∧ g =ᶠ[𝓝 x] f := by
  obtain ⟨r, hr, hB⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  let b : ContDiffBump x := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let R : E → E := fun y ↦ x + b y • (y - x)
  have hR : ContDiff ℝ n R := contDiff_const.add (b.contDiff.smul (contDiff_id.sub contDiff_const))
  have hRU : MapsTo R univ U := by
    intro y _
    by_cases hb : b y = 0
    · simpa [R, hb] using hx
    · have hy : y ∈ ball x r := by
        have hy : y ∈ Function.support b := hb
        simpa only [b.support_eq] using hy
      apply hB
      rw [mem_ball_iff_norm]
      change ‖x + b y • (y - x) - x‖ < r
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg b.nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg _) b.le_one).trans_lt (mem_ball_iff_norm.mp hy)
  refine ⟨f ∘ R, ?_, ?_⟩
  · rw [← contDiffOn_univ]
    exact hf.comp hR.contDiffOn hRU
  · filter_upwards [b.eventuallyEq_one] with y hy
    simp only [Function.comp_apply, R, hy, Pi.one_apply, one_smul, add_sub_cancel]

end ANNS.LocalCalculus
