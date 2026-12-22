module

public import ANNS.ChapterIII.KazamaFactorialTail

/-! # ANNS III.2.202. A concrete asymptotically positive Liouville number -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama.Factorial

open Set Filter Function Metric ANNS
open scoped Topology Real
variable {u z : ℂ} {θ : ℝ} {n : ℕ}
open LiouvilleNumber
open scoped Nat
variable {k q : ℕ}

theorem exponential_lower (hq : 0 < q) :
    1/2 * Real.exp (-(24 * Real.log 10) * q) ≤ intDist (q * liouvilleNumber 10) := by
  obtain ⟨k,hk,hp,e⟩ := choose_denom hq
  rw [intDist_eq,neg_mul,Real.exp_neg,← div_eq_mul_inv,div_div]
  have h := denom_large (k+1)
  exact (one_div_le_one_div_of_le (by linarith : 0 < 2 * denom (k+1))
    (mul_le_mul_of_nonneg_left e (by norm_num))).trans (sep_integer hq hk hp _)

theorem positive : AsymptoticallyPositive (liouvilleNumber 10) :=
  ⟨1 / 2,24*Real.log 10,by norm_num,mul_pos (by norm_num) (Real.log_pos (by norm_num)),
    fun _ hq => exponential_lower hq⟩

theorem liouville : Liouville (liouvilleNumber 10) := by
  simpa using liouville_liouvilleNumber (by decide : (2:ℕ) ≤ 10)

theorem non_diophantine : ¬ ChapterI.Diophantine (liouvilleNumber 10) :=
  ChapterI.not_diophantine_of_liouville liouville

theorem strict_implication : ∃ θ : ℝ, Irrational θ ∧ ¬ ChapterI.Diophantine θ ∧ Bound (phase θ) :=
  ⟨liouvilleNumber 10,liouville.irrational,non_diophantine,(bound_phase_iff _).mpr positive⟩

end ANNS.ChapterIII.Kazama.Factorial

