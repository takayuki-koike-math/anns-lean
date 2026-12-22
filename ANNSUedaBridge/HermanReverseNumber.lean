module

public import ANNSUedaBridge.HermanReverse

/-! # ANNS III.3.11. Reversal preserves the translation number exactly. -/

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
open Brjuno Renormalization CircleKAM
variable {θ C L x y r s t u v A B D : ℝ} {n m i j k : ℕ} {w : ℕ → ℝ}
  {V W : CircleDeg1Liftˣ} {F G : ℂ → ℂ}
open CircleDeg1Lift

theorem reflect_power (U : CircleDeg1Lift) (n : ℕ) (x : ℝ) :
    (reflectLift U ^ n) x = -(U^n) (-x) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',pow_succ',CircleDeg1Lift.mul_apply,CircleDeg1Lift.mul_apply,reflection_apply,ih,neg_neg]

theorem reflect_number (U : CircleDeg1Lift) :
    (reflectLift U).translationNumber = -U.translationNumber := by
  refine tendsto_nhds_unique (reflectLift U).tendsto_translation_number₀
    (U.tendsto_translation_number₀.neg.congr ?_)
  intro n
  simp only [reflect_power,neg_zero,neg_div]

theorem reverse_number (V : CircleDeg1Liftˣ) :
    (reverseTime V:CircleDeg1Lift).translationNumber = (V:CircleDeg1Lift).translationNumber := by
  change (reflectLift (↑V⁻¹:CircleDeg1Lift)).translationNumber = _
  rw [reflect_number,translationNumber_units_inv,neg_neg]

theorem reflect_analytic (a : AnalyticOnNhd ℝ (V:CircleDeg1Lift) univ) :
    AnalyticOnNhd ℝ (reflected V:CircleDeg1Lift) univ :=
  fun _ _ => ((a _ (mem_univ _)).comp (f:=fun t : ℝ => -t) analyticAt_id.neg).neg

end Herman
end
end ANNS.ChapterIII.Dynamics
