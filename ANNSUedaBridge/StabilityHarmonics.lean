module

public import ANNSUedaBridge.StabilityRight

/-! # ANNS III.3.11. Bounds for returns of all orders on the quadratic sequence. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Stability
open Schroeder SmallCycles
variable {α β C c M : ℝ} {q n m j N : ℕ}


theorem large_returns :
    ∃ c : ℝ, 0 < c ∧ ∀ (α : ℝ) (q j : ℕ), 0 < q → 0 < j →
      c ≤ gap (rot (rightAngle α q)) j * q * j := by
  obtain ⟨c,hc,h⟩ := quadratic_constant
  refine ⟨c,hc,fun α q j hq hj => ?_⟩
  let β := rightAngle α q
  let a := round ((j:ℝ)*β)
  let b := ⌊(q:ℝ)*α⌋
  have e : (j:ℝ) * Real.sqrt 2 - ((q*a-j*b:ℤ):ℝ) = ((j:ℝ)*β - a)*q := by
    push_cast
    dsimp only [β,rightAngle,b]
    field_simp
    ring
  have t := h j hj (q*a-j*b)
  rw [e,abs_mul,abs_of_pos (by positivity : (0:ℝ) < q)] at t
  have v : |(j:ℝ)*β - a| ≤ gap (rot β) j := by
    have r : 4 * |(j:ℝ)*β - a| ≤ gap (rot β) j := gap_lower β j
    linarith [abs_nonneg ((j:ℝ)*β - a)]
  exact t.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right v (by positivity)) (by positivity))

theorem gap_continuous (j : ℕ) : Continuous (fun α : ℝ => gap (rot α) j) := by
  simp only [gap,rot_real]
  fun_prop

theorem right_irrational (α : ℝ) (hq : 0 < q) : Irrational (rightAngle α q) := by
  obtain ⟨c,hc,h⟩ := large_returns
  apply (irrational_iff _).mp
  intro j hj e
  have a := hc.trans_le (h α q j hq hj)
  simp [gap,e] at a

end Stability
end
end ANNS.ChapterIII.Dynamics
