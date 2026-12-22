module

public import ANNSUedaBridge.RelationIso

/-! # ANNS IV.1.28. Both direct sums are strict countable LF spaces. -/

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

open DirectSum
namespace Sequence
variable (A : Sequence)

open scoped Sequence

/-- Explicit real stages as used in Chapter I, §6.4. -/
structure Strict : Prop where
  t2 : T2Space A.SumSpace
  increasing : Monotone A.piece
  cover : ∀ x,∃ n,x ∈ A.piece n
  closed : ∀ n,IsClosed (A.piece n : Set A.SumSpace)
  countable : ∀ n,FirstCountableTopology (A.piece n)
  complete : ∀ n,CompleteSpace (A.piece n)
  final : ANNS.StrictLF.IsFinal A.piece

theorem strict (h : A.FrechetStages) : A.Strict := by
  let _ := h.t2
  exact ⟨A.sum_hausdorff,A.partial_mono,A.partial_cover,A.partial_closed,
    A.block_countable h,A.block_complete h,A.isFinal⟩

end Sequence

namespace Differential
open scoped Sequence QuotientGroup

variable {B A : Sequence} (D : Differential B A)

/-- IV.1.28. Both sides of (271) are strict countable LF spaces, and
the cokernel is canonically isomorphic to the quotient on the limits. -/
theorem proposition_1_28 (ha : A.FrechetStages) (hb : B.FrechetStages) :
    (A.paired B).Strict ∧ A.Strict ∧
      ∃ e : (A.SumSpace ⧸ D.relation.toLinearMap.range) ≃L[ℂ] D.Quot,
        ∀ i x,e (D.node i x) = D.boundaries.mkQ (A.leg i x) :=
  ⟨(A.paired B).strict (A.paired_frechet ha hb),A.strict ha,D.cokernelIso,D.cokernelIso_apply⟩

end Differential

end
end ANNS.ChapterIV.JetTopology
