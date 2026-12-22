module

public import ANNSUedaBridge.HermanPairExchange

/-! # ANNS III.3.11. Factoring the two returns through the continued-fraction coordinate. -/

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
def exchangeFactor (H : CircleDeg1Liftˣ) (A : ℝ ≃o ℝ) (x u t : ℝ) :=
  -(H:CircleDeg1Lift) (x+A.symm (-t))/u

theorem exchangeFactor_mono (H : CircleDeg1Liftˣ) (A : ℝ ≃o ℝ) (x : ℝ) (l : 0 < u) :
    Monotone (exchangeFactor H A x u) := by
  intro a b h
  exact div_le_div_of_nonneg_right (neg_le_neg ((H:CircleDeg1Lift).monotone
    (add_le_add_right (A.symm.monotone (neg_le_neg h)) x))) l.le

theorem Circuit.base_factor (c : Circuit V H θ) (n : ℕ) (x y : ℝ) :
    (H:CircleDeg1Lift) (x+(localReturn V θ n x:CircleDeg1Lift) y) =
      (H:CircleDeg1Lift) (x+y) + signedError θ n := by
  rw [localReturn,rebase_apply,show x+((lap V θ n:CircleDeg1Lift) (x+y)-x) =
    (lap V θ n:CircleDeg1Lift) (x+y) by ring,c.lap_formula]

theorem Circuit.factor_period (c : Circuit V H θ) (a : Normalizes (localReturn V θ n x) A)
    (l : 0 < signedError θ n) (t : ℝ) :
    exchangeFactor H A x (signedError θ n) (t+1) =
      exchangeFactor H A x (signedError θ n) t + 1 := by
  have j := c.base_factor n x (A.symm (-(t+1)))
  rw [← a.inverse,show -(t+1)+1 = -t by ring] at j
  rw [exchangeFactor,exchangeFactor,j]
  field_simp
  ring
end Herman
end
end ANNS.ChapterIII.Dynamics
