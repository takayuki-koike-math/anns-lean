module

public import ANNS.ChapterI.CirclePowerDegree

/-! # Finite products of covering maps, used in ANNS I.7.7 -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology

namespace ANNS.AlgebraicTopology

variable {ι : Type*} {X Y : ι → Type*} [∀ i, TopologicalSpace (X i)]
  [∀ i, TopologicalSpace (Y i)]

/-- Pointwise membership is compatible with the actual product/subspace topologies. -/
def piSubtypeHomeomorph (s : ∀ i, Set (X i)) :
    {x : ∀ i, X i // ∀ i, x i ∈ s i} ≃ₜ (∀ i, s i) where
  toFun x i := ⟨x.val i, x.property i⟩
  invFun x := ⟨fun i ↦ (x i).val, fun i ↦ (x i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_pi (fun i ↦
    ((continuous_apply i).comp continuous_subtypeVal).subtype_mk _)
  continuous_invFun := (continuous_pi (fun i ↦
    continuous_subtypeVal.comp (continuous_apply i))).subtype_mk _

/-- Product distributes over a family of spaces as a homeomorphism. -/
def piProdHomeomorph : (∀ i, X i × Y i) ≃ₜ (∀ i, X i) × (∀ i, Y i) where
  toFun x := (fun i ↦ (x i).1, fun i ↦ (x i).2)
  invFun x i := (x.1 i, x.2 i)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- A finite product of covering maps is a covering for the product topologies. -/
theorem isCoveringMap_pi [Finite ι] (f : ∀ i, X i → Y i) (hf : ∀ i, IsCoveringMap (f i)) :
    IsCoveringMap (fun x : ∀ i, X i ↦ fun i ↦ f i (x i)) := by
  intro y
  choose hd U hy hU hpU H hH using fun i ↦ hf i (y i)
  let : ∀ i, DiscreteTopology (f i ⁻¹' {y i}) := hd
  let V : Set (∀ i, Y i) := {x | ∀ i, x i ∈ U i}
  have hV : IsOpen V := by
    have he : V = ⋂ i, {x : ∀ i, Y i | x i ∈ U i} := by ext x; simp [V]
    rw [he]
    exact isOpen_iInter_of_finite (fun i ↦ (hU i).preimage (continuous_apply i))
  have hc : Continuous (fun x : ∀ i, X i ↦ fun i ↦ f i (x i)) :=
    continuous_pi (fun i ↦ (hf i).continuous.comp (continuous_apply i))
  apply IsEvenlyCovered.to_isEvenlyCovered_preimage (I := ∀ i, f i ⁻¹' {y i})
  refine ⟨inferInstance, V, hy, hV, hV.preimage hc, ?_⟩
  let e := (piSubtypeHomeomorph (fun i ↦ f i ⁻¹' U i)).trans
    ((Homeomorph.piCongrRight H).trans
      (piProdHomeomorph.trans
        ((piSubtypeHomeomorph U).symm.prodCongr (Homeomorph.refl (∀ i, f i ⁻¹' {y i})))))
  refine ⟨e, ?_⟩
  intro x
  funext i
  exact hH i ⟨x.val i, x.property i⟩

end ANNS.AlgebraicTopology
