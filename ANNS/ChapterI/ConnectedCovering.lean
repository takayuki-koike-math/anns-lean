module

public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Connected.LocallyPathConnected

/-! # ANNS I.7.28: connected components of covering spaces

The proof follows ANNS: lift paths for surjectivity, shrink an evenly
covered neighborhood to a connected open set, and keep exactly the sheets
which lie in the chosen connected component.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Bundle Topology

namespace ANNS.ConnectedCovering

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]

theorem component_membership_constant {A : Type*} [TopologicalSpace A] [PreconnectedSpace A]
    {f : A → E} (hf : Continuous f) (z : E) (a b : A) :
    f a ∈ connectedComponent z ↔ f b ∈ connectedComponent z := by
  have h : connectedComponent (f a) = connectedComponent (f b) :=
    connectedComponent_eq ((isPreconnected_range hf).subset_connectedComponent
      (mem_range_self a) (mem_range_self b))
  rw [← connectedComponent_eq_iff_mem,← connectedComponent_eq_iff_mem,h]

def swapRestrictions (p : E → X) (C : Set E) (V : Set X) :
    ((fun z : C ↦ p z) ⁻¹' V) ≃ₜ {z : p ⁻¹' V // (z : E) ∈ C} where
  toFun z := ⟨⟨z.1.1,z.2⟩,z.1.2⟩
  invFun z := ⟨⟨z.1.1,z.2⟩,z.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def prodSubtype {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] (T : Set B) :
    {p : A × B // p.2 ∈ T} ≃ₜ A × T where
  toFun z := (z.1.1,⟨z.1.2,z.2⟩)
  invFun z := ⟨(z.1,z.2.1),z.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

variable {p : E → X} {I : Type*} [TopologicalSpace I]
    (t : Trivialization I p) (V : Set X) (hV : V ⊆ t.baseSet) (x₀ : V) (e₀ : E)

def componentFiber : Set I :=
  {i | ((t.preimageHomeomorph hV).symm (x₀,i) : E) ∈ connectedComponent e₀}

theorem sheet_component_iff [PreconnectedSpace V] (z : p ⁻¹' V) :
    (z : E) ∈ connectedComponent e₀ ↔
      ((t.preimageHomeomorph hV) z).2 ∈ componentFiber t V hV x₀ e₀ := by
  let H := t.preimageHomeomorph hV
  have h := component_membership_constant
    (show Continuous (fun x : V ↦ ((H.symm (x,(H z).2)) : E)) by fun_prop)
      e₀ (H z).1 x₀
  change (z : E) ∈ connectedComponent e₀ ↔
    ((H.symm (x₀,(H z).2)) : E) ∈ connectedComponent e₀
  simpa only [Prod.mk.eta,Homeomorph.symm_apply_apply] using h

def componentLocalHomeomorph [PreconnectedSpace V] :
    ((fun z : connectedComponent e₀ ↦ p z) ⁻¹' V) ≃ₜ
      V × componentFiber t V hV x₀ e₀ :=
  (swapRestrictions p (connectedComponent e₀) V).trans
    (((t.preimageHomeomorph hV).subtype
      (sheet_component_iff t V hV x₀ e₀)).trans (prodSubtype _))

theorem componentLocalHomeomorph_projection [PreconnectedSpace V]
    (z : (fun z : connectedComponent e₀ ↦ p z) ⁻¹' V) :
    ((componentLocalHomeomorph t V hV x₀ e₀ z).1 : X) = p z.1 := by
  change (((t.preimageHomeomorph hV) ⟨z.1.1,z.2⟩).1 : X) = _
  rw [Trivialization.preimageHomeomorph_apply]

variable {V hV x₀ e₀ t}

/-- Every connected component maps onto a path-connected base. -/
theorem component_surjective [PathConnectedSpace X] (hp : IsCoveringMap p) (e₀ : E) :
    Function.Surjective (fun z : connectedComponent e₀ ↦ p z) := by
  intro x
  obtain ⟨z,hz⟩ := hp.comp_subtypeVal_pathComponent_surjective e₀ x
  exact ⟨⟨z.1,pathComponent_subset_component e₀ z.2⟩,hz⟩

/-- A connected component inherits a covering map over a connected locally path-connected base. -/
theorem isCoveringMap_component [ConnectedSpace X] [LocallyPathConnectedSpace X]
    (hp : IsCoveringMap p) (e₀ : E) :
    IsCoveringMap (fun z : connectedComponent e₀ ↦ p z) := by
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.mpr ‹ConnectedSpace X›
  intro x
  obtain ⟨z,hz⟩ := component_surjective hp e₀ x
  have : Nonempty (p ⁻¹' {x}) := ⟨⟨z.1,hz⟩⟩
  let t := (hp x).toTrivialization
  have hxt : x ∈ t.baseSet := (hp x).mem_toTrivialization_baseSet
  obtain ⟨V,⟨hVopen,hxV,hVconn⟩,hVsub⟩ :=
    (LocallyConnectedSpace.open_connected_basis x).mem_iff.mp (t.open_baseSet.mem_nhds hxt)
  have : PreconnectedSpace V := isPreconnected_iff_preconnectedSpace.mp hVconn.2
  have : DiscreteTopology (p ⁻¹' {x}) := (hp x).discreteTopology_fiber
  let x₀ : V := ⟨x,hxV⟩
  have he : IsEvenlyCovered (fun z : connectedComponent e₀ ↦ p z) x
      (componentFiber t V hVsub x₀ e₀) :=
    ⟨inferInstance,V,hxV,hVopen,hVopen.preimage (hp.continuous.comp continuous_subtypeVal),
      componentLocalHomeomorph t V hVsub x₀ e₀,
      componentLocalHomeomorph_projection t V hVsub x₀ e₀⟩
  exact he.to_isEvenlyCovered_preimage

/-- The full connected-covering conclusion of I.7.28. -/
theorem lemma_7_28 [ConnectedSpace X] [LocallyPathConnectedSpace X]
    (hp : IsCoveringMap p) (e₀ : E) :
    IsCoveringMap (fun z : connectedComponent e₀ ↦ p z) ∧
      Function.Surjective (fun z : connectedComponent e₀ ↦ p z) ∧
      ConnectedSpace (connectedComponent e₀) := by
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.mpr ‹ConnectedSpace X›
  exact ⟨isCoveringMap_component hp e₀,component_surjective hp e₀,
    isConnected_iff_connectedSpace.mp isConnected_connectedComponent⟩

end ANNS.ConnectedCovering
