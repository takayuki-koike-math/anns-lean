module

public import ANNSUedaBridge.HermanGermFailure

/-! # ANNS III.3.11. Finite descent from an arbitrary continued fraction tail. -/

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
theorem RealObstruction.gauss (h : Irrational θ) (p : RealObstruction (alpha θ (n+1))) :
    RealObstruction (alpha θ n) := by
  rw [alpha_succ] at p
  have a : 1 < (alpha θ n)⁻¹ := (one_lt_inv₀ (alpha_pos h n)).mpr (alpha_lt θ n)
  simpa only [inv_inv] using p.restore.inverse a

theorem RealObstruction.tail (h : Irrational θ) (p : RealObstruction (alpha θ n)) :
    RealObstruction θ := by
  induction n with
  | zero => rw [alpha_zero] at p;exact p.restore
  | succ n ih => exact ih (p.gauss h)
end Herman
end
end ANNS.ChapterIII.Dynamics
