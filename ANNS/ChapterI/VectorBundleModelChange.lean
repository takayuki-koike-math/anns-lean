module

public import ANNS.ChapterI.BundleModelChange
public import Mathlib.Analysis.Normed.Operator.Bilinear

/-! # A continuous linear model change preserves actual vector bundles

The new trivializations are fiberwise linear. Their coordinate changes are
proved to be conjugates by the chosen model equivalence, so their continuity
and the vector-bundle structure follow from the original bundle.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Bundle Topology

namespace ANNS.BundleModelChange

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace X]
    (F G : Type*) [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] (B : X → Type*)
    [∀ x,AddCommGroup (B x)] [∀ x,Module 𝕜 (B x)] [∀ x,TopologicalSpace (B x)]
    [TopologicalSpace (TotalSpace F B)] (q : F ≃L[𝕜] G)

instance trivialization_linear (e : Trivialization F (π F B)) [e.IsLinear 𝕜] :
    letI := totalSpaceTopology F G B
    (trivialization F G B q.toHomeomorph e).IsLinear 𝕜 := by
  let _ := totalSpaceTopology F G B
  refine ⟨fun x hx ↦ ?_⟩
  exact (q.toLinearMap.comp ((e.linear 𝕜 hx).mk' _)).isLinear

omit [∀ x,Module 𝕜 (B x)] [∀ x,TopologicalSpace (B x)] in
theorem trivialization_symm (e : Trivialization F (π F B)) {x : X} (hx : x ∈ e.baseSet) (v : G) :
    letI := totalSpaceTopology F G B
    (trivialization F G B q.toHomeomorph e).symm x v=e.symm x (q.symm v) := by
  let _ := totalSpaceTopology F G B
  have h := (trivialization F G B q.toHomeomorph e).symm_apply_apply_mk hx (e.symm x (q.symm v))
  change (trivialization F G B q.toHomeomorph e).symm x
    (q (e ⟨x,e.symm x (q.symm v)⟩).2)=e.symm x (q.symm v) at h
  rwa [e.apply_mk_symm hx,q.apply_symm_apply] at h

omit [∀ x,TopologicalSpace (B x)] in
theorem coordChange_apply (e e' : Trivialization F (π F B)) [e.IsLinear 𝕜] [e'.IsLinear 𝕜]
    {x : X} (hx : x ∈ e.baseSet ∩ e'.baseSet) (v : G) :
    letI := totalSpaceTopology F G B
    (trivialization F G B q.toHomeomorph e).coordChangeL 𝕜
      (trivialization F G B q.toHomeomorph e') x v=q (e.coordChangeL 𝕜 e' x (q.symm v)) := by
  let _ := totalSpaceTopology F G B
  rw [Trivialization.coordChangeL_apply (trivialization F G B q.toHomeomorph e)
    (trivialization F G B q.toHomeomorph e') hx,Trivialization.coordChangeL_apply e e' hx]
  rw [trivialization_symm F G B q e hx.1]
  rfl

variable [FiberBundle F B] [VectorBundle 𝕜 F B]

theorem vectorBundle :
    letI := totalSpaceTopology F G B
    letI := fiberBundle F G B q.toHomeomorph
    VectorBundle 𝕜 G B := by
  let _ := totalSpaceTopology F G B
  let _ := fiberBundle F G B q.toHomeomorph
  refine {
    trivialization_linear' := ?_
    continuousOn_coordChange' := ?_ }
  · rintro _ ⟨e,he,rfl⟩
    let _ : MemTrivializationAtlas e := ⟨he⟩
    infer_instance
  · rintro _ _ ⟨e,he,rfl⟩ ⟨e',he',rfl⟩
    let _ : MemTrivializationAtlas e := ⟨he⟩
    let _ : MemTrivializationAtlas e' := ⟨he'⟩
    have hc : ContinuousOn (fun x ↦ q.toContinuousLinearMap.comp
        ((e.coordChangeL 𝕜 e' x).toContinuousLinearMap.comp q.symm.toContinuousLinearMap))
        (e.baseSet ∩ e'.baseSet) :=
      continuousOn_const.clm_comp ((continuousOn_coordChange 𝕜 e e').clm_comp continuousOn_const)
    apply hc.congr
    intro x hx
    ext v
    exact coordChange_apply F G B q e e' hx v

end ANNS.BundleModelChange
