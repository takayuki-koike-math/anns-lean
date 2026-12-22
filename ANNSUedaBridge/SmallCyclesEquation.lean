module

public import ANNSUedaBridge.SmallCyclesProduct

/-! # ANNS III.3.14–15, IV.7.4. The reduced fixed-point polynomial of the iterate. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterIII.SmallCycles
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200


open ANNS.ChapterIV.Suspension Polynomial
open Metric
variable {P Q : ℂ[X]} {n m d : ℕ} {μ w : ℂ} {A : ℝ}


def reduced (P : ℂ[X]) (n : ℕ) := (it P n - X).divX

namespace Normalized
variable (h : Normalized P d μ)
include h

theorem multiply (n : ℕ) : reduced P n * X = it P n - X := by
  have hz : (it P n - X).coeff 0 = 0 := by
    rw [coeff_zero_eq_eval_zero,Polynomial.eval_sub,h.it_zero,eval_X,sub_self]
  have he := divX_mul_X_add (it P n - X)
  rw [hz,map_zero,add_zero] at he
  exact he

theorem reduced_zero (n : ℕ) : (reduced P n).eval 0 = μ^n - 1 := by
  rw [← h.it_deriv n,← coeff_zero_eq_eval_zero (derivative (it P n)),coeff_derivative,
    ← coeff_zero_eq_eval_zero,reduced,coeff_divX,coeff_sub]
  simp

theorem reduced_data (hn : 0 < n) :
    (reduced P n).Monic ∧ (reduced P n).natDegree = d^n-1 ∧ 0 < d^n-1 := by
  have he := h.it_gt hn
  have hf := (h.it_monic n).sub_of_left (degree_lt_degree he)
  have hk : (reduced P n) ≠ 0 :=
    fun hz => hf.ne_zero (by rw [← h.multiply,hz,zero_mul])
  have h₁ : (reduced P n).Monic := by
    have hh := hf.leadingCoeff
    rwa [← h.multiply,leadingCoeff_mul,leadingCoeff_X,mul_one] at hh
  have hd : (reduced P n).natDegree + 1 = d^n := by
    simpa only [natDegree_mul hk X_ne_zero,natDegree_X,
      natDegree_sub_eq_left_of_natDegree_lt he,h.it_degree] using
        congrArg natDegree (h.multiply n)
  rw [natDegree_X,h.it_degree] at he
  exact ⟨h₁,by omega,by omega⟩

theorem reduced_root (n : ℕ) (hw : (reduced P n).eval w = 0) :
    (value P)^[n] w = w := by
  have he := congrArg (Polynomial.eval w) (h.multiply n)
  rw [Polynomial.eval_mul,hw,zero_mul,Polynomial.eval_sub,eval_X,it_eval] at he
  exact sub_eq_zero.mp he.symm

end Normalized

end
end ANNS.ChapterIII.SmallCycles
