module

public import ANNS.ChapterI.SchwartzCorrections

/-! # ANNS I.6.56: Schwartz's compact perturbation theorem for Fréchet spaces -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology
open scoped Pointwise

namespace ANNS.CompactPerturbation

section Reduction
variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [Module ℝ E]
  [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F] [T2Space F]

/-- The finite-dimensional reduction allows any positive contraction ratio. -/
theorem exists_small_quotient_ratio (T K : E →L[ℂ] F) (ho : IsOpenMap T)
    (hK : IsCompactOperator K) (r : ℝ) (hr : 0 < r) :
    ∃ U : Set E, (0 : E) ∈ U ∧ IsOpen U ∧ AbsConvex ℝ U ∧
      IsCompact (closure (K '' U)) ∧
      ∃ S : Submodule ℂ F, FiniteDimensional ℂ S ∧
        S.mkQ '' closure (K '' U) ⊆ S.mkQ '' (T '' (r • U)) := by
  obtain ⟨W, hW, hcompact⟩ :=
    (isCompactOperator_iff_exists_mem_nhds_isCompact_closure_image K).mp hK
  obtain ⟨U, hU, hUW⟩ := (nhds_hasBasis_absConvex_open ℝ E).mem_iff.mp hW
  have hc : IsCompact (closure (K '' U)) :=
    hcompact.closure_of_subset ((image_mono hUW).trans subset_closure)
  have hopen : IsOpen (r • U) := (Homeomorph.smulOfNeZero r hr.ne').isOpenMap _ hU.2.1
  have h0 : (0 : F) ∈ T '' (r • U) := ⟨0, ⟨0, hU.1, smul_zero _⟩, T.map_zero⟩
  obtain ⟨S, hS, hs⟩ := compact_mod_finite hc (ho _ hopen) h0
  exact ⟨U, hU.1, hU.2.1, hU.2.2, hc, S, hS, hs⟩

end Reduction

section Frechet
variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
variable [IsUniformAddGroup E] [PolynormableSpace ℂ E]
variable [CompleteSpace E] [FirstCountableTopology E]
variable [Module ℝ E] [IsScalarTower ℝ ℂ E] [ContinuousSMul ℝ E]
variable [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
variable [ContinuousSMul ℂ F] [T2Space F] [CompleteSpace F] [FirstCountableTopology F]
variable [PolynormableSpace ℂ F] [Module ℝ F] [IsScalarTower ℝ ℂ F]

omit [PolynormableSpace ℂ F] in
/-- The algebraic cokernel of a compact perturbation of a surjection is finite-dimensional. -/
theorem finiteDimensional_cokernel (T K : E →L[ℂ] F) (hT : Surjective T)
    (hK : IsCompactOperator K) : FiniteDimensional ℂ (F ⧸ (T + K).range) := by
  let : LocallyConvexSpace ℝ E := (PolynormableSpace.withSeminorms ℂ E).toLocallyConvexSpace
  let : ContinuousSMul ℝ F := IsScalarTower.continuousSMul ℂ
  have ho : IsOpenMap T := FrechetOpen.isOpenMap_frechet (T.restrictScalars ℝ) hT
  obtain ⟨U, hU0, hUo, hUa, hc, S, hS, hsmall⟩ :=
    exists_small_quotient_ratio T K ho hK (1 / 4) (by norm_num)
  let : FiniteDimensional ℂ S := hS
  let : IsClosed (S : Set F) := S.isClosed_of_finiteDimensional
  let : ContinuousSMul ℝ (F ⧸ S) := IsScalarTower.continuousSMul ℂ
  let q : F →L[ℂ] (F ⧸ S) := S.mkQL
  let T' : E →L[ℝ] (F ⧸ S) := (q.comp T).restrictScalars ℝ
  let K' : E →L[ℝ] (F ⧸ S) := (q.comp K).restrictScalars ℝ
  let D : Set (F ⧸ S) := q '' closure (K '' U)
  have hD : IsCompact D := hc.image q.continuous
  have hbalanced : Balanced ℝ (closure (K '' U)) :=
    (hUa.1.image (K.restrictScalars ℝ).toLinearMap).closure
  have hneg : ∀ y ∈ D, -y ∈ D := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨-y, hbalanced.neg_mem_iff.mpr hy, by simp only [map_neg]⟩
  have hKU : K' '' U ⊆ D := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨K x, subset_closure ⟨x, hx, rfl⟩, rfl⟩
  have hsmall' : D ⊆ T' '' ((1 / 4 : ℝ) • U) := by
    intro y hy
    obtain ⟨z, ⟨x, hx, rfl⟩, he⟩ := hsmall hy
    exact ⟨x, hx, he⟩
  have ho' : IsOpenMap T' := S.isOpenMap_mkQ.comp ho
  have hs : Surjective (T' + K') :=
    surjective_of_small_compact T' K' ho' U hU0 hUo D hD hneg hKU hsmall'
  apply finiteDimensional_cokernel_of_quotient_surjective (T + K).toLinearMap S
  intro y
  obtain ⟨x, hx⟩ := hs y
  refine ⟨x, ?_⟩
  change q (T x + K x) = y
  change q (T x) + q (K x) = y at hx
  rwa [map_add]

/-- I.6.56: the perturbed range is closed in the original Fréchet target. -/
theorem closed_range (T K : E →L[ℂ] F) (hT : Surjective T) (hK : IsCompactOperator K) :
    IsClosed ((T + K).range : Set F) := by
  let : FiniteDimensional ℂ (F ⧸ (T + K).range) := finiteDimensional_cokernel T K hT hK
  exact FiniteCodimension.closed_range_frechet (T + K)

/-- I.6.56: the actual quotient cokernel is Hausdorff. -/
theorem cokernel_t2 (T K : E →L[ℂ] F) (hT : Surjective T) (hK : IsCompactOperator K) :
    T2Space (F ⧸ (T + K).range) := by
  let := closed_range T K hT hK
  infer_instance

/-- Schwartz's theorem, with all three conclusions and no external mathematical input. -/
theorem schwartz (T K : E →L[ℂ] F) (hT : Surjective T) (hK : IsCompactOperator K) :
    FiniteDimensional ℂ (F ⧸ (T + K).range) ∧ T2Space (F ⧸ (T + K).range) ∧
      IsClosed ((T + K).range : Set F) :=
  ⟨finiteDimensional_cokernel T K hT hK, cokernel_t2 T K hT hK, closed_range T K hT hK⟩

end Frechet
end ANNS.CompactPerturbation
