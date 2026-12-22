module

public import ANNSUedaBridge.PresentedPullback

/-! # ANNS IV.1.43. A single stage for a closed subspace. -/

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
    [CompleteSpace E] [FirstCountableTopology E] [T2Space E]

omit [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E] [CompleteSpace E] in
theorem Presented.all_of_nonmeagre [ContinuousSMul ℝ E] {s : Set E} (p : Presented E s)
    (h : ¬ IsMeagre s) : ∀ x : E,x ∈ s := by
  cases p with
  | image g =>
    exact ANNS.FrechetOpen.surjective_of_nonmeagre (g.restrictScalars ℝ) h

/-- A closed subspace covered by countably many parametrized subspaces
is contained in one of them. No closedness of the images is assumed. -/
theorem uniform_stage {ι : Type} [Countable ι] (V : Submodule ℂ E)
    (h : IsClosed (V : Set E)) (s : ι → Set E) (p : ∀ i,Presented E (s i))
    (he : ∀ x ∈ V,∃ i,x ∈ s i) : ∃ i,(V : Set E) ⊆ s i := by
  let _ : CompleteSpace V := h.completeSpace_coe
  let _ : IsUniformAddGroup V := V.toAddSubgroup.isUniformAddGroup
  let _ : FirstCountableTopology V :=
    IsInducing.firstCountableTopology (f := V.subtype) .subtypeVal
  let _ : ContinuousSMul ℝ V := IsScalarTower.continuousSMul ℂ
  let _ : LocallyConvexSpace ℝ V := inferInstanceAs (LocallyConvexSpace ℝ (V.restrictScalars ℝ))
  let _ : (uniformity V).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  let W (i : ι) : Set V := V.subtypeL ⁻¹' s i
  have ha : (⋃ i,W i) = univ := eq_univ_of_forall fun x =>
    mem_iUnion.mpr (he x.val x.property)
  have hb : ∃ i,¬ IsMeagre (W i) := by
    by_contra! hh
    exact not_isMeagre_of_isOpen isOpen_univ Set.univ_nonempty
      (ha ▸ isMeagre_iUnion hh)
  obtain ⟨i,hi⟩ := hb
  have hp : Presented V (W i) := (p i).pull V.subtypeL
  exact ⟨i,fun x hx => hp.all_of_nonmeagre hi ⟨x,hx⟩⟩

end
end ANNS.ChapterIV.JetTopology
