module

public import ANNSUedaBridge.HermanStripCriterion

/-! # ANNS III.3.11. Get a holomorphic strip with a prescribed representative of the angle. -/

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
variable {H J : ℂ → ℂ}

variable {g : Circle ≃ₜ Circle} {u : PreservesUnitOrientation g}

theorem BandLift.diff (a : BandLift V F r) : DifferentiableOn ℂ F (strip r) :=
  a.hol.differentiableOn.mono fun z hz => (show |z.im| < r from hz).le

theorem analytic_representative (a : Collar.RealAnalytic g u) (q : unitRotationNumber u = θ) :
    ∃ (V : CircleDeg1Liftˣ) (r : ℝ) (F : ℂ → ℂ), (V:CircleDeg1Lift).translationNumber = θ ∧
      BandLift V F r ∧ ∀ x : ℝ, g (point x) = point ((V:CircleDeg1Lift) x) := by
  obtain ⟨W,v,p⟩ := lift_at_angle u q
  obtain ⟨n,k⟩ := same_class_shift W (unitOrientationLift u) fun x =>
    (p x).symm.trans (unitOrientationLift_projection u x).symm
  have j : AnalyticOnNhd ℝ (W:CircleDeg1Lift) univ := by
    rw [show ⇑(W:CircleDeg1Lift) = _ from funext k]
    exact fun x _ => (a.1 x).add analyticAt_const
  obtain ⟨r,F,d⟩ := exists_band j
  exact ⟨W,r,F,v,d,p⟩

end Herman
end
end ANNS.ChapterIII.Dynamics
