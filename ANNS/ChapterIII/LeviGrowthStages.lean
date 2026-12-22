module

public import ANNS.ChapterIII.FlatConvexFunction
public import ANNS.ChapterIII.LeviScalar

/-! # ANNS III.2.154. Smooth convex functions with arbitrarily prescribed lower bounds on the derivative -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1430000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.QConvexity.Growth

open Set Filter
open scoped ContDiff Topology
variable {n m : ℕ} {t : ℝ} {b : ℕ → ℝ}

def weight (b : ℕ → ℝ) (n : ℕ) := max 0 (b n) / Real.exp (-1)

theorem weight_nonneg (b : ℕ → ℝ) (n : ℕ) : 0 ≤ weight b n :=
  div_nonneg (le_max_left _ _) (Real.exp_pos _).le

def stage (b : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0 => id
  | n+1 => fun t => stage b n t + weight b n * Flatten.cut (n-1) t

theorem stage_smooth (b : ℕ → ℝ) (n : ℕ) : ContDiff ℝ ∞ (stage b n) := by
  induction n with
  | zero => exact contDiff_id
  | succ n ih => exact ih.add (contDiff_const.mul (Flatten.smooth _))

theorem stage_first (b : ℕ → ℝ) (n : ℕ) :
    deriv (stage b (n+1)) = fun t =>
      deriv (stage b n) t + weight b n * deriv (Flatten.cut (n-1)) t := by
  funext t
  have i := ((stage_smooth b n).differentiable (by simp) t).hasDerivAt
  have j := ((Flatten.smooth ((n : ℝ)-1)).differentiable (by simp) t).hasDerivAt
  exact (i.fun_add (j.const_mul _)).deriv

theorem stage_second (b : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    deriv (deriv (stage b (n+1))) t =
      deriv (deriv (stage b n)) t + weight b n * deriv (deriv (Flatten.cut (n-1))) t := by
  have d : ContDiff ℝ ∞ (deriv (stage b n)) :=
    ContDiff.deriv' (by simpa using stage_smooth b n)
  have i := (d.differentiable (by simp) t).hasDerivAt
  have j := ((Flatten.smooth_deriv ((n : ℝ)-1)).differentiable (by simp) t).hasDerivAt
  rw [stage_first]
  exact (i.fun_add (j.const_mul _)).deriv

theorem stage_ge (b : ℕ → ℝ) (n : ℕ) (t : ℝ) : t ≤ stage b n t := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    exact ih.trans (le_add_of_nonneg_right (mul_nonneg (weight_nonneg _ _)
      (Flatten.nonnegative _ _)))

theorem stage_increasing (b : ℕ → ℝ) (t : ℝ) :
    Monotone fun n => deriv (stage b n) t := by
  apply monotone_nat_of_le_succ
  intro n
  rw [stage_first]
  exact le_add_of_nonneg_right (mul_nonneg (weight_nonneg _ _) (Flatten.first_nonneg _ _))

theorem stage_one (b : ℕ → ℝ) (n : ℕ) (t : ℝ) : 1 ≤ deriv (stage b n) t := by
  have e : deriv (stage b 0) t = 1 := (hasDerivAt_id t).deriv
  exact e.ge.trans (stage_increasing b t (Nat.zero_le n))

theorem stage_convex (b : ℕ → ℝ) (n : ℕ) (t : ℝ) : 0 ≤ deriv (deriv (stage b n)) t := by
  induction n with
  | zero =>
    have e : deriv (stage b 0) = fun _ => 1 := funext fun x => (hasDerivAt_id x).deriv
    rw [e,deriv_const]
  | succ n ih =>
    rw [stage_second]
    exact add_nonneg ih (mul_nonneg (weight_nonneg _ _) (Flatten.second_nonneg _ _))

theorem cut_deriv_lower (i : (n : ℝ) ≤ t) :
    Real.exp (-1) ≤ deriv (Flatten.cut (n-1)) t := by
  let c := (n : ℝ) - 1
  have k : c < n := sub_lt_self _ zero_lt_one
  have l : Real.exp (-1) ≤ deriv (Flatten.cut c) n := by
    rw [Flatten.first k,show (n : ℝ)-c = 1 by dsimp [c]; ring,inv_one]
    nlinarith [Real.exp_pos (-1)]
  exact l.trans (((Flatten.convex c).monotoneOn_deriv
    (fun _ _ => (Flatten.smooth c).differentiable (by simp) _)) (mem_univ _) (mem_univ _) i)

theorem stage_lower (b : ℕ → ℝ) (i : (n : ℝ) ≤ t) :
    b n ≤ deriv (stage b (n+1)) t := by
  rw [stage_first]
  have h : weight b n * Real.exp (-1) = max 0 (b n) :=
    div_mul_cancel₀ _ (Real.exp_pos _).ne'
  exact (le_max_right _ _).trans (h.ge.trans
    ((mul_le_mul_of_nonneg_left (cut_deriv_lower i) (weight_nonneg b n)).trans
      (le_add_of_nonneg_left (zero_le_one.trans (stage_one b n t)))))

end ANNS.ChapterIII.QConvexity.Growth
