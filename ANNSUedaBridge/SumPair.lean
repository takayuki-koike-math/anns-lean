module

public import ANNSUedaBridge.CompleteSum

/-! # ANNS IV.1.28. Source of the relation map as a sum of paired stages. -/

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

/-- The systems z and c in formula (271) travel together in the source. -/
def paired (B : Sequence) : Sequence where
  E i := A.E i × B.E i
  move i j l := (A.move i j l).prodMap (B.move i j l)
  same i v := Prod.ext (A.same i v.1) (B.same i v.2)
  chain i j k a b v := Prod.ext (A.chain i j k a b v.1) (B.chain i j k a b v.2)

theorem complete_natural {F : Type*} [AddCommGroup F] [UniformSpace F] [IsUniformAddGroup F]
    [CompleteSpace F] : @CompleteSpace F (IsTopologicalAddGroup.rightUniformSpace F) := by
  rw [IsUniformAddGroup.rightUniformSpace_eq]
  infer_instance

theorem paired_frechet {B : Sequence} (ha : A.FrechetStages) (hb : B.FrechetStages) :
    (A.paired B).FrechetStages := by
  let _ := ha.t2
  let _ := hb.t2
  let _ := ha.count
  let _ := hb.count
  let _ := ha.complete
  let _ := hb.complete
  exact ⟨fun i => inferInstanceAs (T2Space (A.E i × B.E i)),
    fun i => inferInstanceAs (FirstCountableTopology (A.E i × B.E i)),
    fun i => complete_natural (F:=A.E i × B.E i)⟩

end Sequence

end
end ANNS.ChapterIV.JetTopology
