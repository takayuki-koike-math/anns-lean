module

public import ANNSUedaBridge.RelationCokernel
public import ANNSUedaBridge.LimitQuotient

/-! # ANNS IV.1.28. Canonical comparison maps between the two algebraic quotients. -/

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
open scoped Sequence QuotientGroup
namespace Differential
variable {B A : Sequence} (D : Differential B A)

def insert : A.Limit →ₗ[ℂ] D.Cokernel := A.descend D.node D.node_move

theorem insert_leg (i : ℕ) (x : A.E i) : D.insert (A.leg i x) = D.node i x :=
  A.descend_apply D.node D.node_move i x

theorem kills_image : D.boundaries ≤ D.insert.ker := by
  rintro _ ⟨y,rfl⟩
  obtain ⟨i,b,rfl⟩ := B.represents y
  change D.insert (D.onLimit (B.leg i b)) = 0
  rw [D.onLimit_apply,D.insert_leg,D.node_boundary]

def fromLimit : D.Quot →ₗ[ℂ] D.Cokernel :=
  D.boundaries.liftQ D.insert D.kills_image

theorem fromLimit_apply (i : ℕ) (x : A.E i) :
    D.fromLimit (D.boundaries.mkQ (A.leg i x)) = D.node i x := D.insert_leg i x

def sumProject : A.SumSpace →ₗ[ℂ] D.Quot :=
  A.assemble (fun i => D.boundaries.mkQ.comp (A.leg i))

theorem sumProject_single (i : ℕ) (x : A.E i) :
    D.sumProject (A.single i x) = D.boundaries.mkQ (A.leg i x) :=
  A.assemble_single (fun i => D.boundaries.mkQ.comp (A.leg i)) i x

theorem kills_relation : D.relations ≤ D.sumProject.ker := by
  rintro _ ⟨t,rfl⟩
  change D.sumProject (D.relation t) = 0
  induction t using (A.paired B).sum_induction with
  | hz => rw [map_zero,map_zero]
  | hs i b =>
    obtain ⟨x,y⟩ := b
    rw [D.relation_apply,map_add,map_sub,D.sumProject_single,D.sumProject_single,
      D.sumProject_single,A.leg_move,sub_self,zero_add]
    exact (Submodule.Quotient.mk_eq_zero D.boundaries).mpr ⟨_,D.onLimit_apply i y⟩
  | ha x y hx hy => rw [map_add,map_add,hx,hy,add_zero]

def toLimit : D.Cokernel →ₗ[ℂ] D.Quot :=
  D.relations.liftQ D.sumProject D.kills_relation

theorem toLimit_node (i : ℕ) (x : A.E i) :
    D.toLimit (D.node i x) = D.boundaries.mkQ (A.leg i x) :=
  D.sumProject_single i x

end Differential

end
end ANNS.ChapterIV.JetTopology
