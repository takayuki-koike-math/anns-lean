module

public import Oka.CutSeminorms

/-! Separable real Fréchet spaces. Work with the intrinsic uniformity until a compatible invariant metric is needed. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology Classical
namespace Oka.Grauert.Cut
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {E F : Type} [AddCommGroup E] [AddCommGroup F] [Module ℝ E] [Module ℝ F]



structure Frechet (E : Type) [AddCommGroup E] [Module ℝ E] where
  t : TopologicalSpace E
  add : IsTopologicalAddGroup E
  smul : ContinuousSMul ℝ E
  convex : LocallyConvexSpace ℝ E
  haus : T2Space E
  count : SecondCountableTopology E
  complete : @CompleteSpace E (IsTopologicalAddGroup.rightUniformSpace E)

namespace Frechet

def space (H : Frechet E) : Space E := by
  let _ := H.t
  let _ := H.add
  let _ := H.smul
  let _ := H.haus
  let _ := H.count
  let _ := IsTopologicalAddGroup.rightUniformSpace E
  let _ : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  let _ : CompleteSpace E := H.complete
  let _ := IsUniformAddGroup.uniformity_countably_generated (α := E)
  let _ := UniformSpace.metricSpace E
  exact ⟨inferInstance,invariantMetric E,invariant_iso,H.add,H.smul,invariant_complete,
    inferInstanceAs (SeparableSpace E)⟩

def ofUniform (E : Type) [AddCommGroup E] [Module ℝ E] [u : UniformSpace E]
    [IsUniformAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    [T2Space E] [SecondCountableTopology E] [CompleteSpace E] : Frechet E := by
  refine ⟨_,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,?_⟩
  rw [IsUniformAddGroup.rightUniformSpace_eq]
  infer_instance

def induced [UniformSpace F] [IsUniformAddGroup F] [ContinuousSMul ℝ F]
    [LocallyConvexSpace ℝ F] [T2Space F] [SecondCountableTopology F] [CompleteSpace F]
    (j : E →ₗ[ℝ] F) (hj : Function.Injective j) (hc : IsClosed (range j)) : Frechet E := by
  let _ := UniformSpace.comap j inferInstance
  have h : IsUniformInducing j := ⟨rfl⟩
  have e : Topology.IsEmbedding j := ⟨h.isInducing,hj⟩
  let _ : IsUniformAddGroup E := by
    constructor
    apply h.uniformContinuous_iff.mpr
    simp only [Function.comp_def,map_sub]
    exact (h.uniformContinuous.comp uniformContinuous_fst).sub
      (h.uniformContinuous.comp uniformContinuous_snd)
  let _ : ContinuousSMul ℝ E := by
    constructor
    apply h.isInducing.continuous_iff.mpr
    simp only [Function.comp_def,map_smul]
    exact continuous_fst.smul (e.continuous.comp continuous_snd)
  let _ : LocallyConvexSpace ℝ E := h.isInducing.locallyConvexSpace
  let _ := e.t2Space
  let _ := e.secondCountableTopology
  let _ := h.completeSpace hc.isComplete
  exact ofUniform E

theorem quotient [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] [T2Space E] [SecondCountableTopology E] [CompleteSpace E]
    (j : E →ₗ[ℝ] F) (hj : Function.Surjective j) (hc : IsClosed (j.ker : Set E)) :
    ∃ H : Frechet F, let _ := H.t; Continuous j ∧ IsOpenMap j := by
  let K := j.ker
  let _ : IsClosed (K : Set E) := hc
  let _ := IsTopologicalAddGroup.rightUniformSpace (E ⧸ K)
  let _ : IsUniformAddGroup (E ⧸ K) := isUniformAddGroup_of_addCommGroup
  let _ : CompleteSpace (E ⧸ K) := QuotientAddGroup.completeSpace_right E K.toAddSubgroup
  let _ : SecondCountableTopology (E ⧸ K) :=
    Topology.IsOpenQuotientMap.secondCountableTopology (π := K.mkQ)
      ⟨K.mkQ_surjective,K.continuous_mkQ,K.isOpenMap_mkQ⟩
  let _ : LocallyConvexSpace ℝ (E ⧸ K) := by
    constructor
    intro x
    obtain ⟨y,rfl⟩ := K.mkQ_surjective x
    apply hasBasis_self.mpr
    intro t ht
    obtain ⟨s,⟨hs,hc⟩,he⟩ := (LocallyConvexSpace.convex_basis (𝕜 := ℝ) y).mem_iff.mp
      (K.continuous_mkQ.continuousAt ht)
    exact ⟨_,K.isOpenMap_mkQ.image_mem_nhds hs,hc.linear_image K.mkQ,image_subset_iff.mpr he⟩
  let e := j.quotKerEquivOfSurjective hj
  let H := induced e.symm.toLinearMap e.symm.injective
    (by rw [show range e.symm.toLinearMap = univ from e.symm.surjective.range_eq]; exact isClosed_univ)
  let _ := H.t
  have hi : Topology.IsInducing e.symm := ⟨rfl⟩
  have eq : e.symm ∘ j = K.mkQ := funext fun x => e.symm_apply_apply (K.mkQ x)
  let h : (E ⧸ K) ≃ₜ F :=
    ⟨e.toEquiv,hi.continuous_iff.mpr (by
      change Continuous (e.symm ∘ e)
      rw [show e.symm ∘ e = id from funext e.symm_apply_apply]; exact continuous_id),hi.continuous⟩
  refine ⟨H,hi.continuous_iff.mpr (eq.symm ▸ K.continuous_mkQ),?_⟩
  have he : (h ∘ K.mkQ) = j := by
    have hev (y : E ⧸ K) : h y = e y := rfl
    funext x
    rw [Function.comp_apply,hev,← eq,Function.comp_apply]
    exact e.apply_symm_apply (j x)
  rw [← he]
  exact h.isOpenMap.comp K.isOpenMap_mkQ

end Frechet

end Oka.Grauert.Cut
