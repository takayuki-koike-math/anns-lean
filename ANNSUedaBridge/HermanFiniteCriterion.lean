module

public import ANNSUedaBridge.HermanFiniteEntry

/-! # ANNS III.3.11. A single width threshold for all angles in the Herman class. -/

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
variable {d : ℝ → ℝ → ℝ}

theorem rigid_wide (θ : ℝ) (p : 0 < r) :
    Wide (rigid θ) (fun z => (θ:ℂ)+z) θ r := by
  refine ⟨p,fun _ _ => analyticAt_const.add analyticAt_id,
    fun _ _ _ _ e => add_left_cancel e,?_,CircleDeg1Lift.translationNumber_translate θ⟩
  intro x
  rw [rigid_apply,Complex.ofReal_add]

theorem reach_all_widths (a : RotationConjugate V (alpha θ 0)) (h : Irrational θ)
    (r : ℝ) : AtWidth θ V r := by
  refine ⟨1,rigid (alpha θ 1),_,max r 1,?_,le_max_left _ _,rigid_wide _ (by positivity)⟩
  apply Reached.step Reached.start
  rw [alpha_succ]
  exact conjugate_step (alpha_pos h _) a

theorem wide_criterion (p : 1 ≤ C) (q : Margin d)
    (b : ∀ θ : ℝ, Irrational θ → 0 < θ → θ < 1 → SingleStep d B C θ) :
    ∃ R : ℝ, 0 < R ∧ ∀ θ, IsHerman θ → ∀ V,
      AtWidth θ V R ↔ RotationConjugate V (alpha θ 0) := by
  obtain ⟨R,o,j⟩ := wide_entry p q b
  exact ⟨R,o,fun θ h V => ⟨j θ h V,fun k => reach_all_widths k h.1 R⟩⟩

end Herman
end
end ANNS.ChapterIII.Dynamics
