module

public import ANNS.ChapterIII.KazamaIntegerDistance
public import ANNS.ChapterI.Diophantine

/-! # ANNS III.2.198 and III.2.202. Exponential separation and the Chapter I Diophantine condition -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama

open Set Filter Function Metric ANNS
open scoped Topology Real
variable {u z : ℂ} {θ : ℝ} {n : ℕ}

def AsymptoticallyPositive (θ : ℝ) : Prop :=
  ∃ C b : ℝ, 0 < C ∧ 0 < b ∧ ∀ n : ℕ, 0 < n → C * Real.exp (-b*n) ≤ intDist (n*θ)

theorem bound_phase_iff (θ : ℝ) : Bound (phase θ) ↔ AsymptoticallyPositive θ := by
  constructor
  · rintro ⟨C,b,hc,hb,h⟩
    refine ⟨C / (2*π),b,by positivity,hb,fun n hn => ?_⟩
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀' (by positivity)).mpr ((h n hn).trans (delta_bounds θ n).2)
  rintro ⟨C,b,hc,hb,h⟩
  refine ⟨4*C,b,by positivity,hb,fun n hn => ?_⟩
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (h n hn) (by norm_num)).trans (delta_bounds θ n).1

theorem positive_of_diophantine (d : ChapterI.Diophantine θ) : AsymptoticallyPositive θ := by
  obtain ⟨C,hc,τ,ht,h⟩ := d
  have hτ := zero_lt_one.trans ht
  refine ⟨C,τ,hc,hτ,fun n hn => ?_⟩
  rw [intDist_eq,neg_mul,Real.exp_neg,← div_eq_mul_inv]
  apply le_trans _ (h n hn _)
  have p : 0 < (n:ℝ) := by exact_mod_cast hn
  apply div_le_div_of_nonneg_left hc.le (by positivity)
  rw [Real.rpow_def_of_pos p,Real.exp_le_exp,mul_comm τ]
  exact mul_le_mul_of_nonneg_right ((Real.log_le_sub_one_of_pos p).trans (by linarith)) hτ.le

theorem bound_of_diophantine (d : ChapterI.Diophantine θ) : Bound (phase θ) :=
  (bound_phase_iff θ).mpr (positive_of_diophantine d)

theorem positive_irrational (h : AsymptoticallyPositive θ) : Irrational θ := by
  obtain ⟨C,b,hc,_,k⟩ := h
  rintro ⟨q,rfl⟩
  have j := k q.den q.den_pos
  have p : (q.den:ℝ)*(q:ℝ) = (q.num:ℝ) := by
    rw [Rat.cast_def]
    exact mul_div_cancel₀ _ (by exact_mod_cast q.den_ne_zero)
  rw [intDist_eq] at j
  have e := j.trans (round_le _ q.num)
  rw [p,sub_self,abs_zero] at e
  exact (not_lt.mpr e) (by positivity)

end ANNS.ChapterIII.Kazama
