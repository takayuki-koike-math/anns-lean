module

public import ANNSUedaBridge.HermanCeil

/-! # ANNS III.3.11. A continued fraction with finite Brjuno sum which fails the Herman test. -/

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
namespace Herman
open Brjuno Renormalization
variable {θ x y z r t A B C L : ℝ} {m n i j k : ℕ}
variable {a : ℕ → ℕ} {u : ℕ → ℝ}

theorem Entries.rapid_tempered (e : Entries θ rapid) : Tempered θ 3 := by
  intro i
  have h := (e.exponential (i+1) (x := rapid i) (by rw [rapid]) (by positivity)).2
  have t : cost θ (i+1) ≤ 3 * (alpha θ i)⁻¹ := by
    linarith [e.lower i,inv_large θ e.irr i]
  apply (mul_le_mul_of_nonneg_left t (alpha_pos e.irr i).le).trans
  rw [mul_left_comm,mul_inv_cancel₀ (alpha_pos e.irr i).ne',mul_one]

theorem Entries.rapid_height (e : Entries θ rapid) (i : ℕ) :
    height θ i < Real.log (rapid i) := by
  induction i with
  | zero =>
    rw [height,rapid]
    exact Real.log_pos (by norm_num)
  | succ i ih =>
    rw [height,low (ih.trans (e.log_lower i)).le]
    have u := Real.exp_lt_exp.mpr ih
    rw [Real.exp_log (by exact_mod_cast (show 0 < rapid i from rapid_pos i))] at u
    exact u.trans_le (by rw [rapid]; exact (ceil_log (by positivity : (0:ℝ) ≤ rapid i)).1)

theorem Entries.rapid_not_herman (e : Entries θ rapid) : ¬ IsHerman θ :=
  obstruction e.irr (fun i => (e.rapid_height i).trans (e.log_lower i))

end Herman
end
end ANNS.ChapterIII.Dynamics
