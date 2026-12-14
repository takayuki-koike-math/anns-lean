module

public import ANNS.ChapterI.FiniteCodimensionClosed

/-! # ANNS I.6.55 for strict countable LF spaces

The source is enlarged by a finite-dimensional complement. Its embedded
stages are exactly the products of the original stages with that complement.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology

namespace ANNS.FiniteCodimension

section Product
variable {E V : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
variable [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]

/-- Product stages have precisely the product of the original subspace topologies. -/
def productStageEquiv (S : Submodule ℝ E) : (S × V) ≃L[ℝ] S.prod (⊤ : Submodule ℝ V) where
  toFun x := ⟨(x.1.val, x.2), ⟨x.1.property, Submodule.mem_top⟩⟩
  invFun x := (⟨x.val.1, x.property.1⟩, x.val.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := (continuous_subtypeVal.comp continuous_fst |>.prodMk
    continuous_snd).subtype_mk _
  continuous_invFun := ((continuous_fst.comp continuous_subtypeVal).subtype_mk _).prodMk
    (continuous_snd.comp continuous_subtypeVal)

end Product

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
variable [IsUniformAddGroup E] [ContinuousSMul ℂ E]
variable [Module ℝ E] [IsScalarTower ℝ ℂ E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
variable [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
variable [ContinuousSMul ℂ F] [T2Space F]
variable [Module ℝ F] [IsScalarTower ℝ ℂ F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F]

omit [ContinuousSMul ℂ E] in
/-- I.6.55, strict LF case. No additional closed-range or bounded-lift input is used. -/
theorem closed_range_strictLF (f : E →L[ℂ] F) [FiniteDimensional ℂ (F ⧸ f.range)]
    (S : ℕ → Submodule ℝ E) [∀ n, CompleteSpace (S n)] [∀ n, FirstCountableTopology (S n)]
    (hScover : ∀ x : E, ∃ n, x ∈ S n)
    (T : ℕ → Submodule ℝ F) [∀ n, CompleteSpace (T n)] [∀ n, FirstCountableTopology (T n)]
    (hTclosed : ∀ n, IsClosed (T n : Set F))
    (hTcover : ∀ y : F, ∃ n, y ∈ T n) (hfinal : StrictLF.IsFinal T) :
    IsClosed (f.range : Set F) := by
  obtain ⟨V, hv⟩ := f.range.exists_isCompl
  let : FiniteDimensional ℂ V := (f.range.quotientEquivOfIsCompl V hv).finiteDimensional
  let : CompleteSpace V := V.isComplete_of_finiteDimensional.completeSpace_coe
  let : IsUniformAddGroup V := V.toAddSubgroup.isUniformAddGroup
  let : ContinuousSMul ℝ V := IsScalarTower.continuousSMul ℂ
  let : FirstCountableTopology V :=
    (Module.finBasis ℂ V).equivFunL.toHomeomorph.isInducing.firstCountableTopology
  let : LocallyConvexSpace ℝ V :=
    inferInstanceAs (LocallyConvexSpace ℝ (V.restrictScalars ℝ))
  let S' (n : ℕ) : Submodule ℝ (E × V) := (S n).prod ⊤
  let : ∀ n, IsUniformAddGroup (S n) := fun n ↦ (S n).toAddSubgroup.isUniformAddGroup
  let : ∀ n, IsUniformAddGroup (S' n) := fun n ↦ (S' n).toAddSubgroup.isUniformAddGroup
  let : ∀ n, CompleteSpace (S' n) := fun n ↦ by
    have hc := (productStageEquiv (V := V) (S n)).isUniformEmbedding.isComplete_range
    rw [(productStageEquiv (V := V) (S n)).surjective.range_eq] at hc
    exact completeSpace_iff_isComplete_univ.mpr hc
  let : ∀ n, FirstCountableTopology (S' n) := fun n ↦
    (productStageEquiv (V := V) (S n)).symm.toHomeomorph.isInducing.firstCountableTopology
  have hcov : ∀ x : E × V, ∃ n, x ∈ S' n := by
    intro x
    obtain ⟨n, hn⟩ := hScover x.1
    exact ⟨n, hn, Submodule.mem_top⟩
  apply closed_range_of_open_coprod f V hv
  exact StrictLF.isOpenMap_surjective ((f.coprod V.subtypeL).restrictScalars ℝ)
    (coprod_surjective f V hv) S' hcov T hTclosed hTcover hfinal

end ANNS.FiniteCodimension
