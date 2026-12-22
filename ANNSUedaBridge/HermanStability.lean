module

public import ANNSUedaBridge.HermanStripFiniteTime

/-! # ANNS III.3.11. Analytic linearization and strip stability for the unit circle. -/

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
open CircleKAM

/-- The strip criterion for the actual unit circle map with the given
representative of its rotation number. There are no arithmetic assumptions. -/
theorem remark_3_11_stability {θ : ℝ} {g : Circle ≃ₜ Circle}
    {u : PreservesUnitOrientation g} (a : Collar.RealAnalytic g u)
    (q : unitRotationNumber u = θ) :
    ∃ (V : CircleDeg1Liftˣ) (R : ℝ) (F : ℂ → ℂ), (V:CircleDeg1Lift).translationNumber = θ ∧
      Herman.BandLift V F R ∧ (∀ x : ℝ, g (point x) = point ((V:CircleDeg1Lift) x)) ∧
      (Herman.AnalyticRotation g θ ↔
        ∃ r : ℝ, 0 < r ∧ ∀ n : ℕ, MapsTo (F^[n]) (strip r) (strip R)) ∧
      (¬ Herman.AnalyticRotation g θ →
        ∀ t : ℝ, 0 < t → ∀ N : ℕ, ∃ z ∈ strip t, ∃ n > N, Herman.Exit F R z n) := by
  obtain ⟨V,R,F,l,d,h⟩ := Herman.analytic_representative a q
  refine ⟨V,R,F,l,d,h,?_,?_⟩
  · rw [← l,← Herman.strip_criterion d.pos d.diff d.axis h]
    exact ⟨fun ⟨r,e⟩ => ⟨r,e.inner,e.stay⟩,
      fun ⟨r,p,b⟩ => ⟨r,p,d.pos,d.axis,d.diff,b⟩⟩
  intro e t p N
  rw [← l] at e
  exact d.exits (fun k => e (Herman.circle_rotation k h)) p N
end
end ANNS.ChapterIII.Dynamics
