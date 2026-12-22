module

public import ANNSUedaBridge.StrictCokernel
public import ANNS.ChapterI.StrictLFFiniteCodimension

/-! # ANNS IV.1.29. Finite-dimensional cohomology is Hausdorff. -/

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

theorem closed_relations (ha : A.FrechetStages) (hb : B.FrechetStages)
    [FiniteDimensional ℂ D.Cokernel] : IsClosed (D.relations : Set A.SumSpace) := by
  have hs := (A.paired B).strict (A.paired_frechet ha hb)
  have ht := A.strict ha
  let _ := ht.t2
  let _ := hs.complete
  let _ := hs.countable
  let _ := ht.complete
  let _ := ht.countable
  exact ANNS.FiniteCodimension.closed_range_strictLF D.relation
    (A.paired B).piece hs.cover A.piece ht.closed ht.cover ht.final

theorem finite_t2 (ha : A.FrechetStages) (hb : B.FrechetStages)
    [FiniteDimensional ℂ D.Cokernel] : T2Space D.Cokernel := by
  let _ := (A.strict ha).t2
  have := D.closed_relations ha hb
  infer_instance

/-- IV.1.29 for the quotient by the relations (271). -/
theorem proposition_1_29 (ha : A.FrechetStages) (hb : B.FrechetStages)
    [FiniteDimensional ℂ D.Cokernel] :
    T2Space D.Cokernel ∧ Nonempty (D.Cokernel ≃L[ℂ] (Fin (Module.finrank ℂ D.Cokernel) → ℂ)) := by
  let _ := D.finite_t2 ha hb
  exact ⟨inferInstance,⟨(Module.finBasis ℂ D.Cokernel).equivFunL⟩⟩

end Differential
end
end ANNS.ChapterIV.JetTopology
