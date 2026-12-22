module

public import ANNSUedaBridge.HermanWallTrace

/-! # ANNS III.3.11. On the inner band the two weights recover the full row. -/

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
theorem wall_left (p : Profile N f) (j : EdgeJet d 3 M F)
    (l : 1 ≤ A) (s : 0 ≤ d) (i : -1/12 < z.re) (a : z.re-A ≤ -1/2)
    (o : ∀ x, -1/12 < x → f x = 0) : wallPiece A d f F z = 0 := by
  have t := (bot_weight s).left p j l i a o
  rw [neg_neg] at t
  rw [wallPiece,Pi.add_apply,upperPiece,lowerPiece,(top_weight s).left p j l i a o,t,zero_add]

theorem wall_right (p : Profile N f) (j : EdgeJet d 3 M F)
    (l : 1 ≤ A) (s : 0 ≤ d) (i : -1/2 < z.re-A) (a : z.re-A < 1/12) :
    wallPiece A d f F z =
      f (z.re-A) * ((topWeight d z.im + botWeight d z.im) * F (z-A)) := by
  have t := (bot_weight s).right p j l i a
  rw [neg_neg] at t
  rw [wallPiece,Pi.add_apply,upperPiece,lowerPiece,(top_weight s).right p j l i a,t,
    ← mul_add,← add_mul]
end Herman
end
end ANNS.ChapterIII.Dynamics
