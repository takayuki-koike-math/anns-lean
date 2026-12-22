module

public import ANNSUedaBridge.ClosedEquations

/-! # ANNS IV.2.27. IV.1.40 and inverse images of spaces of solutions. -/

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

variable {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
    [IsUniformAddGroup E] [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E]
    [CompleteSpace E] [FirstCountableTopology E]
    {F : Type} [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [T2Space F]

/-- A closed subspace with its given subspace topology presents its underlying set. -/
theorem Presented.closed (V : Submodule ℂ E) (h : IsClosed (V : Set E)) :
    Presented E V := by
  let _ : CompleteSpace V := h.completeSpace_coe
  let _ : IsUniformAddGroup V := V.toAddSubgroup.isUniformAddGroup
  let _ : FirstCountableTopology V :=
    IsInducing.firstCountableTopology (f := V.subtype) .subtypeVal
  let _ : ContinuousSMul ℝ V := IsScalarTower.continuousSMul ℂ
  let _ : LocallyConvexSpace ℝ V := inferInstanceAs (LocallyConvexSpace ℝ (V.restrictScalars ℝ))
  have e : (V : Set E) = Set.range V.subtypeL := Subtype.range_coe.symm
  rw [e]
  exact .image _

omit [IsUniformAddGroup E] [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E]
    [CompleteSpace E] [FirstCountableTopology E] [IsTopologicalAddGroup F] [T2Space F] in
theorem Presented.map {s : Set E} (h : Presented E s) (f : E →L[ℂ] F) :
    Presented F (f '' s) := by
  cases h with
  | image g =>
    rw [← Set.range_comp]
    exact Presented.image (f.comp g)

theorem Presented.pull {s : Set F} (h : Presented F s) (f : E →L[ℂ] F) :
    Presented E (f ⁻¹' s) := by
  cases h with
  | @image G _ _ _ _ _ _ _ _ _ g =>
    let p := ContinuousLinearMap.fst ℂ E G
    let q := ContinuousLinearMap.snd ℂ E G
    let L := f.comp p - g.comp q
    have a : f ⁻¹' Set.range g = p '' (L.ker : Set (E × G)) := by
      ext x
      constructor
      · rintro ⟨y,hy⟩
        refine ⟨(x,y),?_,rfl⟩
        exact sub_eq_zero.mpr hy.symm
      rintro ⟨⟨x,y⟩,hxy,rfl⟩
      exact ⟨y,(sub_eq_zero.mp hxy).symm⟩
    rw [a]
    exact (Presented.closed (E := E × G) L.ker L.isClosed_ker).map p

end
end ANNS.ChapterIV.JetTopology
