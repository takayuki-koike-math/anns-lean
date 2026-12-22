module

public import ANNSUedaBridge.StabilityTheorem

/-! # ANNS III.3.11. The quadratic Liouville bound, with exponent two. -/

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


theorem quadratic_constant :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ), 0 < n → ∀ m : ℤ,
      c ≤ |n * Real.sqrt 2 - m| * (n:ℝ) := by
  let p : Polynomial ℤ := Polynomial.X^2 - Polynomial.C 2
  have d : p.natDegree = 2 := Polynomial.natDegree_X_pow_sub_C ..
  have u : p ≠ 0 := fun e => by simp [e] at d
  have t : (p.map (algebraMap ℤ ℝ)).eval (Real.sqrt 2) = 0 := by
    simp [p,Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  obtain ⟨c,hc,h⟩ := ANNS.ChapterI.theorem_1_4 irrational_sqrt_two p u t
  refine ⟨c,hc,fun n hn m => ?_⟩
  have g := h m n hn
  rw [d,div_le_iff₀ (by positivity)] at g
  have v : (n:ℝ) * Real.sqrt 2 - m = (Real.sqrt 2 - m / (n:ℝ)) * n := by
    field_simp
  rw [v,abs_mul,abs_of_pos (by positivity : 0 < (n:ℝ)),mul_assoc,← sq]
  exact g

end Stability
end
end ANNS.ChapterIII.Dynamics
