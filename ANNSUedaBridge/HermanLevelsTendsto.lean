module

public import ANNSUedaBridge.HermanLevelsLength

/-! # ANNS III.3.11. The signed return lengths tend uniformly to zero. -/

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
theorem turn_uniform (V : CircleDeg1Liftˣ) : UniformContinuous (V:CircleDeg1Lift) := by
  have u := isCompact_Icc.uniformContinuousOn_of_continuous
    (show ContinuousOn (V:CircleDeg1Lift) (Icc (-1:ℝ) 2) from (toOrderIso V).continuous.continuousOn)
  refine Metric.uniformContinuous_iff.mpr fun ε l => ?_
  obtain ⟨δ,d,q⟩ := Metric.uniformContinuousOn_iff.mp u ε l
  refine ⟨min δ 1,by positivity,fun x y p => ?_⟩
  have b := abs_lt.mp (show |x-y| < 1 by rw [← Real.dist_eq]; exact lt_of_lt_of_le p (min_le_right _ _))
  have j := Int.floor_le x
  have k := Int.lt_floor_add_one x
  have t := q (x-⌊x⌋) (by constructor <;> linarith) (y-⌊x⌋)
    (by constructor <;> linarith) (by rw [dist_sub_right]; exact lt_of_lt_of_le p (min_le_left _ _))
  rwa [map_sub_int,map_sub_int,dist_sub_right] at t

theorem Circuit.small (c : Circuit V H θ) (u : 0 < M) :
    ∀ᶠ n in atTop, ∀ x, |offsetAt (lap V θ n) x| < M := by
  obtain ⟨δ,d,p⟩ := Metric.uniformContinuous_iff.mp (turn_uniform H⁻¹) M u
  filter_upwards [(signed_limit c.irr).eventually (Metric.ball_mem_nhds _ d)] with n t
  intro x
  have l := p (a:=(H:CircleDeg1Lift) ((lap V θ n:CircleDeg1Lift) x)) (b:=(H:CircleDeg1Lift) x)
    (by rw [c.lap_formula,Real.dist_eq,add_sub_cancel_left]; simpa [Real.dist_eq] using t)
  rwa [units_inv_apply_apply,units_inv_apply_apply,Real.dist_eq] at l
end Herman
end
end ANNS.ChapterIII.Dynamics
