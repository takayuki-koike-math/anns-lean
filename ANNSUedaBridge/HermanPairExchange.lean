module

public import ANNSUedaBridge.HermanPairPrepared

/-! # ANNS III.3.11. The negative return acting on the quotient by the positive return. -/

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
theorem Circuit.return_commute (c : Circuit V H θ) (n k : ℕ) (x : ℝ) :
    Function.Commute (localReturn V θ n x:CircleDeg1Lift) (localReturn V θ k x:CircleDeg1Lift) := by
  intro y
  simp only [localReturn,rebase_apply]
  rw [show x + ((lap V θ k:CircleDeg1Lift) (x+y) - x) = (lap V θ k:CircleDeg1Lift) (x+y) by ring,
    show x + ((lap V θ n:CircleDeg1Lift) (x+y) - x) = (lap V θ n:CircleDeg1Lift) (x+y) by ring,
    c.lap_commute]

def exchangeOrder (A : ℝ ≃o ℝ) (Q : CircleDeg1Liftˣ) :=
  (A.symm.trans (toOrderIso Q)).trans A

theorem exchange_apply (A : ℝ ≃o ℝ) (Q : CircleDeg1Liftˣ) (x : ℝ) :
    exchangeOrder A Q x = A ((Q:CircleDeg1Lift) (A.symm x)) := rfl

theorem Normalizes.exchange_period (a : Normalizes P A)
    (e : Function.Commute (P:CircleDeg1Lift) (Q:CircleDeg1Lift)) (x : ℝ) :
    exchangeOrder A Q (x+1) = exchangeOrder A Q x + 1 := by
  rw [exchange_apply,exchange_apply,a.inverse,← e _,a.move]

def exchange (a : Normalizes P A)
    (e : Function.Commute (P:CircleDeg1Lift) (Q:CircleDeg1Lift)) :=
  reflected (circleUnit _ (a.exchange_period e))

theorem exchanged (a : Normalizes P A)
    (e : Function.Commute (P:CircleDeg1Lift) (Q:CircleDeg1Lift)) (x : ℝ) :
    (exchange a e:CircleDeg1Lift) x = -A ((Q:CircleDeg1Lift) (A.symm (-x))) := rfl
end Herman
end
end ANNS.ChapterIII.Dynamics
