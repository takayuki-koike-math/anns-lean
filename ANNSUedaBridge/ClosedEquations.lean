module

public import ANNSUedaBridge.AutomaticContinuity

/-! # ANNS IV.2.27. Compact convergence and projections of solution spaces. -/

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

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    {G : Type} [AddCommGroup G] [Module ℂ G] [UniformSpace G] [IsUniformAddGroup G]
    [ContinuousSMul ℂ G] [LocallyConvexSpace ℝ G]
    [CompleteSpace G] [FirstCountableTopology G]

/-- Projection of a simultaneous solution space. We keep the parametrization
by a closed subspace, without assuming closedness of its projection. -/
theorem Presented.equations {ι : Type*} (q : G →L[ℂ] E) (L : ι → G →L[ℂ] ℂ) :
    Presented E {x | ∃ y : G, q y = x ∧ ∀ i,L i y = 0} := by
  let V : Submodule ℂ G := ⨅ i,(L i).ker
  have hv (y : G) : y ∈ V ↔ ∀ i,L i y = 0 := Submodule.mem_iInf (fun i => (L i).ker)
  have hc : IsClosed (V : Set G) := by
    rw [show (V : Set G) = ⋂ i,((L i).ker : Set G) from by
      ext y; rw [mem_iInter]; exact hv y]
    exact isClosed_iInter fun i => (L i).isClosed_ker
  let _ : CompleteSpace V := hc.completeSpace_coe
  let _ : IsUniformAddGroup V := V.toAddSubgroup.isUniformAddGroup
  let _ : FirstCountableTopology V :=
    IsInducing.firstCountableTopology (f := V.subtype) .subtypeVal
  let _ : ContinuousSMul ℝ V := IsScalarTower.continuousSMul ℂ
  let _ : LocallyConvexSpace ℝ V := inferInstanceAs (LocallyConvexSpace ℝ (V.restrictScalars ℝ))
  have e : {x | ∃ y : G,q y = x ∧ ∀ i,L i y = 0} = Set.range (q.comp V.subtypeL) := by
    ext x
    exact ⟨fun ⟨y,h,a⟩ => ⟨⟨y,(hv y).mpr a⟩,h⟩,
      fun ⟨y,h⟩ => ⟨y.val,h,(hv _).mp y.property⟩⟩
  rw [e]
  exact .image _

end
end ANNS.ChapterIV.JetTopology
