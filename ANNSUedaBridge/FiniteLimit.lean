module

public import ANNSUedaBridge.FiniteCokernel

/-! # ANNS IV.1.29. Finite dimensionality for the limit and target cohomology. -/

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

/-- IV.1.29 transported to any TVS presentation of the cohomology group. -/
theorem finite_comparison (ha : A.FrechetStages) (hb : B.FrechetStages)
    {H : Type*} [AddCommGroup H] [Module ℂ H] [TopologicalSpace H]
    (e : D.Cokernel ≃L[ℂ] H) [FiniteDimensional ℂ H] :
    T2Space H ∧ Nonempty (H ≃L[ℂ] (Fin (Module.finrank ℂ H) → ℂ)) := by
  let _ : FiniteDimensional ℂ D.Cokernel := e.symm.toLinearEquiv.finiteDimensional
  let _ := D.finite_t2 ha hb
  let b := (Module.finBasis ℂ H).map e.symm.toLinearEquiv
  exact ⟨e.toHomeomorph.t2Space,⟨e.symm.trans b.equivFunL⟩⟩

theorem finite_limit (ha : A.FrechetStages) (hb : B.FrechetStages)
    [FiniteDimensional ℂ D.Quot] :
    T2Space D.Quot ∧ Nonempty (D.Quot ≃L[ℂ] (Fin (Module.finrank ℂ D.Quot) → ℂ)) :=
  D.finite_comparison ha hb D.cokernelIso

end Differential
end
end ANNS.ChapterIV.JetTopology
