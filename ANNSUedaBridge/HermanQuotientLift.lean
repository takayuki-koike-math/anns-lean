module

public import ANNSUedaBridge.HermanQuotientTail
public import ANNSUedaBridge.HermanRowsLift

/-! # ANNS III.3.11. Global analytic conjugacy at every real representative of the rotation number. -/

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
theorem SmoothPair.normalized_global (s : SmoothPair V) (h : IsHerman θ)
    (e : (V:CircleDeg1Lift).translationNumber = alpha θ 0) :
    RotationConjugate V (alpha θ 0) := by
  obtain ⟨_,c⟩ := s.circuit h.1 e
  exact c.global_analytic h

theorem SmoothPair.global_analytic (s : SmoothPair V) (h : IsHerman θ)
    (e : (V:CircleDeg1Lift).translationNumber = θ) :
    RotationConjugate V θ := by
  apply undo_normalization
  apply ((rigid_smooth _).mul s).normalized_global h
  rw [change_number,e,alpha_zero,Int.fract,Int.cast_neg]
  ring
end Herman
end
end ANNS.ChapterIII.Dynamics
