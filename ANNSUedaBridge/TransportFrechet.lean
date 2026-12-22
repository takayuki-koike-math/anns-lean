module

public import ANNSUedaBridge.ConvexSequence

/-! # ANNS IV.2.28. Transporting the projective uniformity through the comparison. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 160000
set_option Elab.async false

namespace JetSystem
section Transport
variable {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    [UniformSpace N] (e : M ≃ₗ[ℂ] N)

@[instance_reducible] def pulled : UniformSpace M := UniformSpace.comap e inferInstance

theorem uniform_inducing : let _ := pulled e; IsUniformInducing e := by
  let _ := pulled e
  exact ⟨rfl⟩

theorem transport [CompleteSpace N] [FirstCountableTopology N] [T2Space N]
    [IsUniformAddGroup N] [PolynormableSpace ℂ N] :
    let _ := pulled e
    IsUniformAddGroup M ∧ PolynormableSpace ℂ M ∧ T2Space M ∧
      FirstCountableTopology M ∧ CompleteSpace M := by
  let _ := pulled e
  have h := uniform_inducing e
  have j : IsEmbedding e := ⟨h.isInducing,e.injective⟩
  refine ⟨IsUniformInducing.isUniformAddGroup e.toLinearMap h,
    PolynormableSpace.induced e.toLinearMap,j.t2Space,h.isInducing.firstCountableTopology,
    h.completeSpace ?_⟩
  rw [e.surjective.range_eq]
  exact isComplete_univ

def transportIso :
    let _ := pulled e
    M ≃L[ℂ] N := by
  let _ := pulled e
  have h := (uniform_inducing e).isInducing
  refine ⟨e,h.continuous,h.continuous_iff.mpr ?_⟩
  exact continuous_id.congr (fun x => (e.apply_symm_apply x).symm)

end Transport
end JetSystem
end
end ANNS.ChapterIV.JetTopology
