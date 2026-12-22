module

public import ANNSUedaBridge.HermanCyclePeriod

/-! # ANNS III.3.11. A precise geometric step for the inverse induction. -/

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
open Brjuno Renormalization
variable {θ x y z D C A B R r s t u v w L : ℝ} {m n k i j N : ℕ}
open CircleKAM CircleDeg1Lift Complex
variable {V W U : CircleDeg1Liftˣ} {F G H J : ℂ → ℂ} {a b d h ξ ζ : ℂ} {q p : ℕ}
  {f : ℕ → ℂ → ℂ} {ν : ℕ → ℝ}
/-- The part of Yoccoz's inverse induction needed here. Both the fixed
point and the transfer apply to the same new map. -/
structure Transfers (A s : ℝ) (F G : ℂ → ℂ) : Prop where
  seed : 1000*s ≤ A → Loop G 0 1 (1/2)
  carry : ∀ {p q : ℕ} {t : ℝ}, 0 < t → t < 2 → Loop F p q t →
    Loop G q (p + digitNat A * q) (shrink A * t)

def InverseStep (D : ℝ) : Prop :=
  ∀ {A r s : ℝ}, Room D A r s → ∀ {V : CircleDeg1Liftˣ} {F : ℂ → ℂ},
    BoundedLift V F (Int.fract A) s →
    ∃ W G, BoundedLift W G A⁻¹ r ∧ Transfers A s F G

theorem Transfers.mark (h : Irrational θ)
    (a : Transfers (alpha θ n)⁻¹ s F G) (l : n < k) (m : Mark θ (n+1) k F) :
    Mark θ n k G := by
  unfold Mark
  rw [label_next θ l]
  exact (a.carry (ceiling_pos h _ _) (ceiling_small h _ _) m).weaken (shrink_ceiling h l)

theorem Transfers.start (h : Irrational θ)
    (a : Transfers (alpha θ n)⁻¹ (ν (n+1)) F G) (u : Hit θ ν n) : Mark θ n n G := by
  rw [Mark,label_self]
  exact (a.seed u).weaken (ceiling_at h n)
end Herman
end
end ANNS.ChapterIII.Dynamics
