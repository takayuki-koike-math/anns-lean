module

public import ANNSUedaBridge.HermanPairStitch

/-! # ANNS III.3.11. Compatibility with the real change of period. -/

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
open CircleKAM Renormalization CircleDeg1Lift Convergents
variable {V H P Q W : CircleDeg1Liftˣ} {θ α E L M x y z u v t a b : ℝ}
  {n k j i m : ℕ} {p : ℤ}
open Complex
variable {F G J : ℂ → ℂ} {w h ξ ζ : ℂ} {s r R d K C : ℝ}
variable {B : ℂ → ℂ} {A : ℝ ≃o ℝ} {ε : ℝ}
theorem ReturnPair.compatible (q : ReturnPair P Q F G R b d)
    (p : PeriodChart P F B r) (s : 1 ≤ r) : ∃ A, Compatible P B A := by
  have j : Fundamental P (realChart P B) := by
    refine ⟨fun x h => p.real_hol s x (unit_inside h),
      fun _ h => p.real_pos s q.unit (unit_inside h),?_⟩
    filter_upwards [p.seam,Ioo_mem_nhds (show (-1/25:ℝ)<0 by norm_num)
      (by norm_num : (0:ℝ) < 1/25)] with y e i
    have h : y ∈ longInterval := ⟨i.1.le,by linarith [i.2]⟩
    have k : y+1 ∈ longInterval := ⟨by linarith [i.1],by linarith [i.2]⟩
    apply ofReal_injective
    rw [p.real_value k,← q.axis,p.real_value h,ofReal_add,ofReal_one,e,scaled,
      mul_div_cancel₀ _ (ofReal_ne_zero.mpr q.unit.ne')]
  obtain ⟨A,m,e⟩ := j.continue_on q.smooth q.sign (convex_Icc _ _).isPreconnected
    (unit_inside (left_mem_Icc.mpr zero_le_one)) (p.real_hol s)
  exact ⟨A,m,e⟩

theorem ReturnPair.first_hol (q : ReturnPair P Q F G R b d) (z : ‖w‖ ≤ R) :
    AnalyticAt ℂ (scaled P F) w := by
  rw [show scaled P F = fun w => discrepancy P F w + (w+1) from
    funext fun w => by rw [discrepancy,sub_add_cancel]]
  exact (q.first.reg w z).add (analyticAt_id.add analyticAt_const)
end Herman
end
end ANNS.ChapterIII.Dynamics
