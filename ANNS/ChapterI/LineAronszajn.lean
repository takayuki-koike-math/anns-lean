module

public import ANNS.ChapterI.SecondJetContinuation

/-! # I.8.65. The system principle follows without any input in dimension one. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace

namespace ANNS.UniqueContinuation

open Filter Topology Metric
open scoped ContDiff

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem norm_real_map (A : ℝ →L[ℝ] F) : ‖A 1‖=‖A‖ := by
  apply le_antisymm
  · simpa using A.le_opNorm 1
  · apply A.opNorm_le_bound (norm_nonneg _)
    intro t
    calc
      ‖A t‖ = ‖A (t • (1:ℝ))‖ := by simp
      _ ≤ ‖A 1‖ * ‖t‖ := by rw [map_smul,norm_smul,mul_comm]

theorem line_principle : BallPrinciple (Module.Basis.singleton Unit ℝ) F := by
  intro a f x r K _ hr ha hf hb z hz he
  apply second_order isOpen_ball (convex_ball x r).isPreconnected hf _ hz he
  intro y hy
  have hp : 0 < a y () () := by
    have hh := ha.2.2 y hy (fun _ ↦ 1) (fun h ↦ one_ne_zero (congrFun h ()))
    simpa using hh
  have ho := isOpen_ball.mem_nhds hy
  have hc := (ha.1 () ()).continuousOn.continuousAt ho
  let m := a y () ()/2
  have hm : 0 < m := half_pos hp
  refine ⟨K/m,div_nonneg hr.le hm.le,?_⟩
  have hi : m < a y () () := half_lt_self hp
  filter_upwards [ho,hc.preimage_mem_nhds (lt_mem_nhds hi)] with t ht ht'
  have ht'' : m ≤ a t () () := le_of_lt ht'
  have h := hb t ht
  simp only [principal,Fintype.sum_unique,Module.Basis.singleton_apply,norm_smul,
    norm_real_map,Real.norm_eq_abs,abs_of_pos (hm.trans_le ht'')] at h
  rw [div_mul_eq_mul_div,le_div_iff₀ hm,mul_comm]
  exact (mul_le_mul_of_nonneg_right ht'' (norm_nonneg _)).trans h

end ANNS.UniqueContinuation
