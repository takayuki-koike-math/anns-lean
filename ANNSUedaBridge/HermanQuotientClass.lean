module

public import ANNSUedaBridge.HermanQuotientLift
public import ANNSUedaBridge.HermanStripCriterion

/-! # ANNS III.3.11. Analyticity for all representatives of one circle diffeomorphism. -/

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
variable {g : Circle ≃ₜ Circle} {o : PreservesUnitOrientation g}

theorem smooth_of_lift (s : Collar.RealAnalytic g o)
    (p : ∀ x : ℝ, g (CircleKAM.point x) = CircleKAM.point ((V:CircleDeg1Lift) x)) : SmoothPair V := by
  obtain ⟨m,t⟩ := same_class_shift V (unitOrientationLift o) fun x =>
    (p x).symm.trans (unitOrientationLift_projection o x).symm
  have e : V = rigid m * unitOrientationLift o := by
    apply Units.ext
    ext x
    rw [t,Units.val_mul,CircleDeg1Lift.mul_apply,rigid_apply,add_comm]
  rw [e]
  exact (rigid_smooth _).mul ⟨fun x _ => s.1 x,fun x _ => s.2 x⟩

theorem rotation_at_angle (h : IsHerman θ) (a : Collar.RealAnalytic g o)
    (q : unitRotationNumber o = θ) :
    ∃ V : CircleDeg1Liftˣ, (∀ x : ℝ, g (CircleKAM.point x) = CircleKAM.point ((V:CircleDeg1Lift) x)) ∧
      RotationConjugate V θ := by
  obtain ⟨V,e,p⟩ := lift_at_angle o q
  exact ⟨V,p,(smooth_of_lift a p).global_analytic h e⟩
end Herman
end
end ANNS.ChapterIII.Dynamics
