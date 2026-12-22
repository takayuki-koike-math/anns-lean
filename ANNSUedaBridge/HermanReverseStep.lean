module

public import ANNSUedaBridge.HermanReverseNumber

/-! # ANNS III.3.11. Exchange of periods expressed using forward iterates of the original map. -/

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

theorem reverse_conjugate (a : RotationConjugate V θ) :
    RotationConjugate (reverseTime V) θ := by
  obtain ⟨K,p,q,c⟩ := a
  refine ⟨reflected K,reflect_analytic p,reflect_analytic q,?_⟩
  intro x
  rw [reverse_apply,reflected_apply,neg_neg,reflected_apply]
  congr 1
  have t := c (-(x+θ))
  rw [show -(x+θ)+θ = -x by ring] at t
  rw [← t,units_inv_apply_apply]

theorem reverse_iff (V : CircleDeg1Liftˣ) (θ : ℝ) :
    RotationConjugate (reverseTime V) θ ↔ RotationConjugate V θ :=
  ⟨fun a => by simpa only [reverse_twice] using reverse_conjugate a, reverse_conjugate⟩

/-- Represent the change of period by following the original lift
forward and then reversing the induced circle map. -/
def ForwardStep (V W : CircleDeg1Liftˣ) (θ : ℝ) := ReturnStep V (reverseTime W) θ

theorem ForwardStep.number (s : ForwardStep V W (alpha θ n)) (h : Irrational θ)
    (v : (V:CircleDeg1Lift).translationNumber = alpha θ n) :
    (W:CircleDeg1Lift).translationNumber = alpha θ (n+1) := by
  rw [← reverse_number W]
  exact ReturnStep.rotation s h v

theorem ForwardStep.conjugate (s : ForwardStep V W (alpha θ n)) (h : Irrational θ) :
    RotationConjugate W (alpha θ (n+1)) ↔ RotationConjugate V (alpha θ n) :=
  (reverse_iff W _).symm.trans (ReturnStep.conjugate s h)

end Herman
end
end ANNS.ChapterIII.Dynamics
