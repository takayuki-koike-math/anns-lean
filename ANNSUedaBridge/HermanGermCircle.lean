module

public import ANNSUedaBridge.HermanGermAnalytic

/-! # ANNS III.3.11. Passing between analytic lifts and the whole circle. -/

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
open Renormalization Complex
open scoped ComplexConjugate
variable {A M N H R x y s r d u t c L : ℝ} {z w a b : ℂ}
  {U V F G J B K : ℂ → ℂ} {f g h : ℝ → ℂ} {P : ℂ ≃ₜ ℂ}
variable {T W : CircleDeg1Liftˣ} {b₁ b₂ : ℝ → ℝ} {δ : ℝ}
open CircleKAM CircleDeg1Lift Renormalization
variable {D θ α : ℝ} {ι : ℝ ≃o ℝ} {n : ℕ}
theorem SmoothPair.analytic_circle (s : SmoothPair T) :
    Collar.RealAnalytic (unitCircleHomeomorph T) (unitCircleHomeomorph_positive T) := by
  obtain ⟨H,J,w,j⟩ := analytic_pair s.1 s.2
  exact Collar.analytic_of_extensions w j _

def GloballyLinearizable (θ : ℝ) : Prop :=
  ∀ (g : Circle ≃ₜ Circle) (o : PreservesUnitOrientation g),
    Collar.RealAnalytic g o → unitRotationNumber o = θ → AnalyticRotation g θ

theorem GloballyLinearizable.not_obstruction (p : GloballyLinearizable θ) :
    ¬ RealObstruction θ := by
  rintro ⟨T,s,j,w⟩
  have k : unitRotationNumber (unitCircleHomeomorph_positive T) = θ := by
    rw [unitCircleHomeomorph_rotation,← j]
    rfl
  have h := (p _ _ s.analytic_circle k).lift (point_map T)
  rw [j] at h
  exact w h

theorem global_iff_not_obstruction : GloballyLinearizable θ ↔ ¬ RealObstruction θ := by
  refine ⟨GloballyLinearizable.not_obstruction,?_⟩
  intro h g o a k
  obtain ⟨T,e,p⟩ := lift_at_angle o k
  have t : RotationConjugate T θ := by
    by_contra v
    exact h ⟨T,smooth_of_lift a p,e,v⟩
  exact circle_rotation t p

theorem InverseStep.global_iff (b : InverseStep D) (l : 1 ≤ D) (h : Irrational θ) :
    GloballyLinearizable θ ↔ IsHerman θ := by
  refine ⟨fun p => ?_,fun u _ _ a k => remark_3_11_analytic u a k⟩
  by_contra o
  exact p.not_obstruction (b.real_obstruction l h o)
end Herman
end
end ANNS.ChapterIII.Dynamics
