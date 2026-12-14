module

public import ANNS.ChapterI.CircleFirstOrderAdjoint

/-! # High-order Leibniz coefficients on actual smooth circle functions

The finite coefficients come from mathlib's iterated derivative product rule.
Padding to any larger order is proved using vanishing binomial coefficients.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function Topology MeasureTheory
open scoped lp ContDiff Classical ComplexConjugate

namespace ANNS.CircleSobolev
local instance : Fact (0 < 2*Real.pi) := ⟨circle_period_pos⟩

theorem smoothDerivative_order_zero (f : smoothCircle) : smoothDerivative 0 f=f := by
  apply smoothCircle_ext_lift
  intro t
  rw [smoothDerivative_coe,iteratedDeriv_zero]

theorem smoothDerivative_mul_expansion (m : ℕ) (a f : smoothCircle) :
    smoothDerivative m (smoothMultiplyLM a f)=
      ∑ i : Fin (m+1),(m.choose i.val : ℂ) •
        smoothMultiplyLM (smoothDerivative (m-i.val) a) (smoothDerivative i.val f) := by
  apply smoothCircle_ext_lift
  intro t
  simp only [Submodule.coe_sum,ContinuousMap.sum_apply,Submodule.coe_smul,ContinuousMap.smul_apply]
  change (smoothDerivative m (smoothMultiplyLM a f)).val (t : AddCircle (2*Real.pi))=
    ∑ i : Fin (m+1),(m.choose i.val : ℂ)*
      ((smoothDerivative (m-i.val) a).val (t : AddCircle (2*Real.pi))*
        (smoothDerivative i.val f).val (t : AddCircle (2*Real.pi)))
  simp only [smoothDerivative_coe]
  have he : (fun s : ℝ ↦ (smoothMultiplyLM a f).val (s : AddCircle (2*Real.pi)))=
      (fun s : ℝ ↦ f.val (s : AddCircle (2*Real.pi)))*(fun s : ℝ ↦ a.val (s : AddCircle (2*Real.pi))) := by
    funext s
    exact mul_comm _ _
  rw [he,iteratedDeriv_mul ((smoothCircle_contDiff f).of_le (by simp)).contDiffAt
    ((smoothCircle_contDiff a).of_le (by simp)).contDiffAt,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem smoothDerivative_mul_expansion_le (m k : ℕ) (hmk : m ≤ k) (a f : smoothCircle) :
    smoothDerivative m (smoothMultiplyLM a f)=
      ∑ i : Fin (k+1),(m.choose i.val : ℂ) •
        smoothMultiplyLM (smoothDerivative (m-i.val) a) (smoothDerivative i.val f) := by
  induction k,hmk using Nat.le_induction with
  | base => exact smoothDerivative_mul_expansion m a f
  | succ k hmk ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc,Fin.val_last,Nat.choose_eq_zero_of_lt (by omega : m < k+1),
        Nat.cast_zero,zero_smul,add_zero]
      exact ih

end ANNS.CircleSobolev
