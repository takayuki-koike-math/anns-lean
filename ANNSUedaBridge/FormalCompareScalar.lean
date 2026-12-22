module

public import ANNSUedaBridge.FormalCompareValue

/-! # ANNS IV.6.1–4 and IV.6.15. The scalar section never vanishes and transforms by the difference cocycle -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open CategoryTheory Opposite
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence ThickModel QuotientCoherence
open scoped Classical
open RossiTest
namespace FormalPrinciple
variable {X : Type} [TopologicalSpace X] {L : ComplexGeometry.Atlas X}
    {x : X} {f g : X → ℂ} {U V : Opens X} {Z : Set X} {n : ℕ}

namespace Bundle
open AlgebraicGeometry Descent
variable {W : Opens X}
variable {M N : Sheaf L W} {S T : Opens W}

variable (b : Framing M) (c : Framing N) (E : N.over S ≅ M.over S)


namespace Scalar
open Coordinates

theorem ne (p : b.I × c.I) (u : x ∈ spread S)
    (h : x ∈ ((transition b).difference (transition c)).U p) :
    showSec (read b c E p) x ≠ 0 := by
  let z : W := ⟨x,spread_le u⟩
  let T := place b c S p
  let y : T := ⟨z,(spread_iff z).mp (present b c p u h)⟩
  have t : T ≤ S := inf_le_left.trans inf_le_left
  have i : T ≤ chart b p.1 := inf_le_left.trans inf_le_right
  have j : T ≤ chart c p.2 := inf_le_right
  change showSec (read b c E p) y.val.val ≠ 0
  rw [pt_value b c E p t i j y]
  intro a
  have v := congrArg (pt L y) (cancels E (b.frame p.1) (c.frame p.2) t i j)
  rw [map_mul,a,zero_mul,map_one] at v
  exact zero_ne_one v

theorem law (p q : b.I × c.I) (u : x ∈ spread S)
    (h : x ∈ ((transition b).difference (transition c)).U p)
    (k : x ∈ ((transition b).difference (transition c)).U q) :
    ((transition b).difference (transition c)).g p q x * showSec (read b c E q) x =
      showSec (read b c E p) x := by
  apply (Transition.difference_formula h k).mpr
  let z : W := ⟨x,spread_le u⟩
  let T := place b c S p ⊓ place b c S q
  let y : T := ⟨z,(spread_iff z).mp (present b c p u h),(spread_iff z).mp (present b c q u k)⟩
  have t : T ≤ S := inf_le_left.trans (inf_le_left.trans inf_le_left)
  have i : T ≤ chart b p.1 := inf_le_left.trans (inf_le_left.trans inf_le_right)
  have j : T ≤ chart c p.2 := inf_le_left.trans inf_le_right
  have i' : T ≤ chart b q.1 := inf_le_right.trans (inf_le_left.trans inf_le_right)
  have j' : T ≤ chart c q.2 := inf_le_right.trans inf_le_right
  have v := congrArg (pt L y) (change_frame E (b.frame p.1) (c.frame p.2)
    (b.frame q.1) (c.frame q.2) t i j i' j')
  rw [map_mul,map_mul,← coeff_pt b p.1 q.1 i i' y,← coeff_pt c p.2 q.2 j j' y,
    ← pt_value b c E p t i j y,← pt_value b c E q t i' j' y] at v
  exact v

end Scalar
end Bundle
end FormalPrinciple
end
end ANNS.ChapterIV.JetTopology
