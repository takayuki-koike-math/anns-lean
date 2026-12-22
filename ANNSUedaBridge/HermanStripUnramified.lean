module

public import ANNSUedaBridge.HermanStripBackward

/-! # ANNS III.3.11. Irrationality rules out a critical inverse orbit modulo the period. -/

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
open CircleKAM CircleDeg1Lift Complex
variable {θ r R s t x y : ℝ} {V L : CircleDeg1Liftˣ} {F G : ℂ → ℂ}
  {z w : ℂ} {n m : ℕ}
variable {f : ℝ → ℝ} {U : CircleDeg1Lift}

theorem MeanLimit.distinct (a : MeanLimit (V:CircleDeg1Lift) f)
    (h : Irrational (V:CircleDeg1Lift).translationNumber) (x : ℝ) :
    Injective (fun n => Int.fract (priorPoint V x n)) := by
  intro n m e
  have b := congrArg f e
  simp only [Int.fract,a.integer,a.prior] at b
  by_contra u
  have z : (↑m:ℤ)-n ≠ 0 := by omega
  apply (h.intCast_mul z).ne_int (⌊priorPoint V x n⌋ - ⌊priorPoint V x m⌋)
  push_cast
  linarith

theorem MeanLimit.positive (a : MeanLimit (V:CircleDeg1Lift) f)
    (h : Irrational (V:CircleDeg1Lift).translationNumber)
    (d : Differentiable ℝ (V:CircleDeg1Lift)) (x : ℝ) : 0 < deriv f x := by
  refine lt_of_le_of_ne a.monotone.deriv_nonneg ?_
  intro e
  apply (infinite_range_of_injective (a.distinct h x)).not_finite
  apply a.critical.subset
  rintro _ ⟨n,rfl⟩
  exact ⟨⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩,
    (a.deriv_fract _).trans (a.prior_deriv d e.symm n)⟩

end Herman
end
end ANNS.ChapterIII.Dynamics
