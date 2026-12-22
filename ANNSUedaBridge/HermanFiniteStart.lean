module

public import ANNSUedaBridge.HermanFiniteThreshold

/-! # ANNS III.3.11. An arbitrary finite prefix without lower estimates on its intermediate widths. -/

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

/-- Only record the real changes of period before a large width has
been attained. The choice of forward or backward conventions can vary. -/
inductive Reached (θ : ℝ) (V : CircleDeg1Liftˣ) : ℕ → CircleDeg1Liftˣ → Prop where
  | start : Reached θ V 0 V
  | step {n : ℕ} {U W : CircleDeg1Liftˣ} : Reached θ V n U →
      ReturnStep U W (alpha θ n) → Reached θ V (n+1) W
  | forward {n : ℕ} {U W : CircleDeg1Liftˣ} : Reached θ V n U →
      ForwardStep U W (alpha θ n) → Reached θ V (n+1) W

theorem Reached.conjugate (u : Reached θ V n W) (h : Irrational θ) :
    RotationConjugate W (alpha θ n) ↔ RotationConjugate V (alpha θ 0) := by
  induction u with
  | start => rfl
  | step _ a ih => exact (a.conjugate h).trans ih
  | forward _ a ih => exact (a.conjugate h).trans ih

theorem Reached.number (u : Reached θ V n W) (h : Irrational θ)
    (b : (V:CircleDeg1Lift).translationNumber = alpha θ 0) :
    (W:CircleDeg1Lift).translationNumber = alpha θ n := by
  induction u with
  | start => exact b
  | step _ a ih => exact a.rotation h ih
  | forward _ a ih => exact a.number h ih

theorem Chain.reached {P : ℕ → CircleDeg1Liftˣ} (s : Chain θ P) (n : ℕ) :
    Reached θ (P 0) n (P n) := by
  induction n with
  | zero => exact .start
  | succ n ih => exact .step ih (s.change n)

end Herman
end
end ANNS.ChapterIII.Dynamics
