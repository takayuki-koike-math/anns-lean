module

public import ANNS.ChapterIII.LeviGrowthStages

/-! # ANNS III.2.154. A global change of variable with a prescribed lower bound for its logarithmic derivative -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.QConvexity.Growth

open Set Filter
open scoped ContDiff Topology
variable {n m : ℕ} {t : ℝ} {b : ℕ → ℝ}

theorem stable (b : ℕ → ℝ) (h : t+1 < n) (i : n ≤ m) :
    stage b m t = stage b n t := by
  induction m, i using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have l : (n : ℝ) ≤ k := by exact_mod_cast hk
    simp only [stage,Flatten.flat (show t ≤ (k:ℝ)-1 by linarith),mul_zero,add_zero,ih]

def limit (b : ℕ → ℝ) (t : ℝ) : ℝ :=
  stage b (Classical.choose (exists_nat_gt (t+1))) t

theorem limit_eq (b : ℕ → ℝ) (h : t+1 < n) : limit b t = stage b n t := by
  let m := Classical.choose (exists_nat_gt (t+1))
  have i : t+1 < m := Classical.choose_spec (exists_nat_gt (t+1))
  rcases le_total m n with l|l
  · exact (stable b i l).symm
  exact stable b h l

theorem limit_near (b : ℕ → ℝ) (h : t+1 < n) :
    limit b =ᶠ[𝓝 t] stage b n := by
  filter_upwards [gt_mem_nhds (show t < (n : ℝ)-1 by linarith)] with x hx
  exact limit_eq b (by linarith)

theorem limit_smooth (b : ℕ → ℝ) : ContDiff ℝ ∞ (limit b) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  obtain ⟨n,h⟩ := exists_nat_gt (t+1)
  exact (stage_smooth b n).contDiffAt.congr_of_eventuallyEq (limit_near b h)

theorem slope (b : ℕ → ℝ) (t : ℝ) : 1 ≤ deriv (limit b) t := by
  obtain ⟨n,h⟩ := exists_nat_gt (t+1)
  rw [(limit_near b h).deriv_eq]
  exact stage_one b n t

theorem curvature (b : ℕ → ℝ) (t : ℝ) : 0 ≤ deriv (deriv (limit b)) t := by
  obtain ⟨n,h⟩ := exists_nat_gt (t+1)
  rw [(limit_near b h).deriv.deriv_eq]
  exact stage_convex b n t

theorem prescribed (b : ℕ → ℝ) (h : (n : ℝ) ≤ t) : b n ≤ deriv (limit b) t := by
  obtain ⟨m,i⟩ := exists_nat_gt (t+1)
  have e : n+1 ≤ m := by
    exact_mod_cast (show (n:ℝ)+1 ≤ m by linarith)
  rw [(limit_near b i).deriv_eq]
  exact (stage_lower b h).trans (stage_increasing b t e)

/-- The exponential of the locally stationary sequence of convex functions. -/
def change (b : ℕ → ℝ) (t : ℝ) := Real.exp (limit b t)

theorem smooth (b : ℕ → ℝ) : ContDiff ℝ ∞ (change b) :=
  (limit_smooth b).exp

theorem unbounded (b : ℕ → ℝ) : Tendsto (change b) atTop atTop :=
  Real.tendsto_exp_atTop.comp (tendsto_atTop_mono
    (fun t => show id t ≤ limit b t from stage_ge _ _ t) tendsto_id)

theorem first (b : ℕ → ℝ) :
    deriv (change b) = fun t => change b t * deriv (limit b) t :=
  funext fun t => ((limit_smooth b).differentiable (by simp) t).hasDerivAt.exp.deriv

theorem first_pos (b : ℕ → ℝ) (t : ℝ) : 0 < deriv (change b) t := by
  rw [first]
  exact mul_pos (Real.exp_pos _) (zero_lt_one.trans_le (slope b t))

theorem second (b : ℕ → ℝ) (t : ℝ) :
    deriv (deriv (change b)) t =
      deriv (change b) t * deriv (limit b) t + change b t * deriv (deriv (limit b)) t := by
  have l : ContDiff ℝ ∞ (deriv (limit b)) := ContDiff.deriv' (by simpa using limit_smooth b)
  conv_lhs => rw [first]
  exact (((smooth b).differentiable (by simp) t).hasDerivAt.fun_mul
    (l.differentiable (by simp) t).hasDerivAt).deriv

theorem control (b : ℕ → ℝ) (h : (n : ℝ) ≤ t) :
    deriv (change b) t * b n ≤ deriv (deriv (change b)) t := by
  rw [second]
  exact (mul_le_mul_of_nonneg_left (prescribed b h) (first_pos b t).le).trans
    (le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le (curvature b t)))

theorem second_nonneg (b : ℕ → ℝ) (t : ℝ) : 0 ≤ deriv (deriv (change b)) t := by
  rw [second]
  exact add_nonneg (mul_nonneg (first_pos _ _).le (zero_le_one.trans (slope _ _)))
    (mul_nonneg (Real.exp_pos _).le (curvature _ _))

end ANNS.ChapterIII.QConvexity.Growth

