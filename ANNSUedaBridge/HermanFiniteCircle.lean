module

public import ANNSUedaBridge.HermanFiniteCriterion

/-! # ANNS III.3.11. Finite entry criterion in the original angular coordinate. -/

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
open CircleKAM Renormalization Herman

/-- Under the one-step estimate, the geometric condition for a given
map is just the existence of one sufficiently wide induced map. -/
theorem remark_3_11_finite {B C : ℝ} {d : ℝ → ℝ → ℝ}
    (p : 1 ≤ C) (q : Margin d)
    (b : ∀ θ : ℝ, Irrational θ → 0 < θ → θ < 1 → SingleStep d B C θ) :
    ∃ R : ℝ, 0 < R ∧ ∀ θ, IsHerman θ → ∀ (g : Circle ≃ₜ Circle)
      (V : CircleDeg1Liftˣ), (V:CircleDeg1Lift).translationNumber = Int.fract θ →
      (∀ x : ℝ, g (CircleKAM.point x) = CircleKAM.point ((V:CircleDeg1Lift) x)) →
      (AnalyticRotation g θ ↔ AtWidth θ V R) := by
  obtain ⟨R,r,c⟩ := wide_criterion p q b
  refine ⟨R,r,?_⟩
  intro θ h g V j l
  rw [c θ h V,alpha_zero]
  constructor
  · intro y
    have a := y.lift l
    rwa [j] at a
  intro a
  obtain ⟨k,u,e,t⟩ := circle_rotation a l
  rw [point_fract] at t
  exact ⟨k,u,e,t⟩
end
end ANNS.ChapterIII.Dynamics
