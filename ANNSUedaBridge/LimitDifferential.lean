module

public import ANNSUedaBridge.ConvexDescent
public import ANNS.ChapterI.FrechetQuotient

/-! # ANNS IV.1.27–28. The coboundary on inductive limits and its quotient. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 110000
set_option Elab.async false

/-- A morphism of sequences, in particular the coboundary into cocycles. -/
structure Differential (B A : Sequence) where
  d : ∀ i,B.E i →L[ℂ] A.E i
  natural : ∀ i j (l : i ≤ j) x,A.move i j l (d i x) = d j (B.move i j l x)

namespace Differential
variable {B A : Sequence} (D : Differential B A)

def component (i : ℕ) : B.E i →ₗ[ℂ] A.Limit :=
  (A.leg i).comp (D.d i).toLinearMap

theorem commutes (i j : ℕ) (l : i ≤ j) (x : B.E i) :
    D.component j (B.move i j l x) = D.component i x := by
  change A.leg j (D.d j (B.move i j l x)) = A.leg i (D.d i x)
  rw [← D.natural,A.leg_move]

def onLimit : B.Limit →L[ℂ] A.Limit where
  toLinearMap := B.descend D.component D.commutes
  cont := B.continuous_descend D.component
    (fun i => (A.continuous i).comp (D.d i).continuous) D.commutes

theorem onLimit_apply (i : ℕ) (x : B.E i) :
    D.onLimit (B.leg i x) = A.leg i (D.d i x) :=
  B.descend_apply D.component D.commutes i x

open scoped QuotientGroup
abbrev boundaries := D.onLimit.toLinearMap.range
abbrev Quot := A.Limit ⧸ D.boundaries

theorem convex : PolynormableSpace ℂ D.Quot :=
  (ANNS.Frechet.quotient_withSeminorms (PolynormableSpace.withSeminorms ℂ A.Limit)
    D.boundaries).toPolynormableSpace

end Differential

end
end ANNS.ChapterIV.JetTopology
