module

public import ANNSUedaBridge.HermanAbelDerivative

/-! # ANNS III.3.11. Matching the complex period chart with the real Abel coordinate. -/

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
open CircleKAM CircleDeg1Lift
variable {V W : CircleDeg1Liftˣ} {b c : ℝ → ℝ} {x y t α r : ℝ} {m n : ℤ} {k : ℕ}
open Complex
variable {F G B : ℂ → ℂ} {z w : ℂ} {ε : ℝ} {A : ℝ ≃o ℝ}

theorem PeriodChart.fundamental (a : PeriodChart V F B r)
    (p : 1 ≤ r) (q : Quiet V F α ε (r+100)) :
    Fundamental V (realChart V B) := by
  refine ⟨fun _ h => a.real_hol p _ (unit_inside h),
    fun _ h => a.real_pos p q.scale_pos (unit_inside h),?_⟩
  filter_upwards [a.seam,Ioo_mem_nhds (show (-1/25:ℝ)<0 by norm_num)
    (by norm_num : (0:ℝ) < 1/25)] with y e j
  have h : y ∈ longInterval := ⟨j.1.le,by linarith [j.2]⟩
  have k : y+1 ∈ longInterval := ⟨by linarith [j.1],by linarith [j.2]⟩
  apply ofReal_injective
  rw [a.real_value k,← q.data.real,a.real_value h]
  rw [ofReal_add,ofReal_one,e,scaled,mul_div_cancel₀ _ (ofReal_ne_zero.mpr q.scale_pos.ne')]

structure Compatible (V : CircleDeg1Liftˣ) (B : ℂ → ℂ) (A : ℝ ≃o ℝ) : Prop where
  normal : Normalizes V A
  match_axis : EqOn A.symm (realChart V B) longInterval

theorem PeriodChart.compatible (a : PeriodChart V F B r)
    (p : 1 ≤ r) (q : Quiet V F α ε (r+100)) : ∃ A, Compatible V B A := by
  have o : 0 < (V:CircleDeg1Lift).translationNumber := q.data.number.symm ▸ q.pos
  obtain ⟨T,n,e⟩ := (a.fundamental p q).continue_on q.data.real_analytic o
    (convex_Icc _ _).isPreconnected (unit_inside (left_mem_Icc.mpr zero_le_one)) (a.real_hol p)
  exact ⟨T,n,e⟩

end Herman
end
end ANNS.ChapterIII.Dynamics
