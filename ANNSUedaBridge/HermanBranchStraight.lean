module

public import ANNSUedaBridge.HermanBranchBuffers

/-! # ANNS III.3.11. Move forward by one in the original coordinate. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Herman
open Renormalization CircleKAM CircleDeg1Lift Complex
open scoped ComplexConjugate
variable {D A M d s t r u v R c L : ℝ} {V W : CircleDeg1Liftˣ} {F G J K B : ℂ → ℂ}
  {z w x y a b ξ ζ η μ : ℂ} {p q i j n k m : ℕ} {e : ℤ}
def straight (J : ℂ → ℂ) (z : ℂ) := invFun J (J z+1)

theorem PeriodData.straight_value (a : PeriodData A d r F J)
    (i : z ∈ straightRegion A d) : J (straight J z) = J z+1 ∧
      AnalyticAt ℂ (straight J) z := by
  obtain ⟨h,k⟩ := straight_interior i
  have u := a.chart.buffer k
  have w : dist (J z+1) (z+1) < 1/1000 := by
    rw [dist_eq_norm,add_sub_add_right_eq_sub]
    exact (a.chart.near z).trans_lt (by norm_num)
  have t := (a.chart.buffer h).reg (mem_closedBall_self (by norm_num))
  exact ⟨u.back w,(u.inverse w).comp (f:=fun v => J v+1) (t.add analyticAt_const)⟩

theorem PeriodData.straight_size (a : PeriodData A d r F J)
    (i : z ∈ straightRegion A d) : ‖straight J z-(z+1)‖ ≤ 1/10000 := by
  have u := a.chart.near (straight J z)
  rw [(a.straight_value i).1,norm_sub_rev] at u
  apply (norm_sub_le_norm_sub_add_norm_sub _ (J z+1) _).trans
  rw [add_sub_add_right_eq_sub]
  linarith [a.chart.near z]
end Herman
end
end ANNS.ChapterIII.Dynamics
