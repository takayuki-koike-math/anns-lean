module

public import ANNSUedaBridge.CircleBrjunoBlock

/-! # ANNS III.3.11. Inverting the nonzero frequencies at controlled cost. -/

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
namespace CircleKAM
open Brjuno
variable {θ A B C M R r s d q k x y : ℝ} {n j i m : ℕ}
open Complex Renormalization MeasureTheory
open scoped ComplexConjugate
variable {z w : ℂ} {F G H U : ℂ → ℂ} {l p : ℤ}


def response (F : ℂ → ℂ) (θ : ℝ) (l : ℤ) (z : ℂ) :=
  modeAt F l z / (wv l θ - 1)
def correction (F : ℂ → ℂ) (θ q : ℝ) (z : ℂ) :=
  ∑ l ∈ block q, response F θ l z

theorem Stage.individual (s : Stage θ k q d) (h : Signal F r M)
    (hz : z ∈ band (r-d)) (hl : l ∈ block q) :
    ‖response F θ l z‖ ≤ M * q * decay d l := by
  have qp := zero_lt_one.trans_le s.one
  by_cases hn : l = 0
  · have p := h.nonneg
    simp only [response,hn,wv_zero,sub_self,div_zero,norm_zero]
    exact mul_nonneg (mul_nonneg p qp.le) (decay_pos _ _).le
  have lo : 1/q ≤ ‖wv l θ - 1‖ :=
    (div_le_div_of_nonneg_right (by norm_num : (1:ℝ) ≤ 2) qp.le).trans (s.gap_lower hl hn)
  rw [response,norm_div]
  apply (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) lo).trans
  rw [one_div,div_inv_eq_mul,mul_right_comm M]
  exact mul_le_mul_of_nonneg_right (h.reduced s.pos hz l) qp.le

theorem Stage.amplitude (s : Stage θ k q d) (h : Signal F r M)
    (hz : z ∈ band (r-d)) :
    ‖correction F θ q z‖ ≤ M * Real.exp (4*k) := by
  have pq := zero_lt_one.trans_le s.one
  have p := h.nonneg
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun _ hi => s.individual h hz hi)).trans ?_)
  rw [← Finset.mul_sum,mul_assoc,show 4*k = k+3*k by ring,Real.exp_add]
  have w : ∑ l ∈ block q, decay d l ≤ Real.exp (3*k) :=
    ((decay_summable s.pos).sum_le_tsum _ (fun l _ => (decay_pos _ _).le)).trans s.decay_bound
  have hp : 0 ≤ ∑ l ∈ block q, decay d l := Finset.sum_nonneg (fun _ _ => (decay_pos _ _).le)
  exact mul_le_mul_of_nonneg_left (mul_le_mul s.upper w hp (Real.exp_pos _).le) p

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
