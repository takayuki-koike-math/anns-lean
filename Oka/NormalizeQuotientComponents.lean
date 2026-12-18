module

public import Oka.StructureSheaf
public import Mathlib.Topology.Connected.TotallyDisconnected

/-! A chain criterion for components in a quotient with finitely many components upstairs. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- For a quotient of a space with finitely many components, the images of
the components generate the relation of lying in the same component. -/
theorem clopen_of_saturated {π : Y → X} (c : Topology.IsQuotientMap π)
    [Finite (ConnectedComponents Y)] (S : Set X)
    (k : ∀ y z : Y, ConnectedComponents.mk y = ConnectedComponents.mk z →
      π z ∈ S → π y ∈ S) : IsClopen S := by
  have : T1Space (ConnectedComponents Y) := by
    constructor
    intro i
    apply ConnectedComponents.isQuotientMap_coe.isClosed_preimage.mp
    obtain ⟨y,rfl⟩ := ConnectedComponents.surjective_coe i
    convert (isClosed_connectedComponent (x := y)) using 1
    exact Set.ext fun _ => ConnectedComponents.coe_eq_coe'
  let E := ConnectedComponents.mk '' (π ⁻¹' S)
  have hc : IsClopen E := ⟨(Set.toFinite E).isClosed,isOpen_discrete _⟩
  have he : π ⁻¹' S = ConnectedComponents.mk ⁻¹' E := by
    ext y
    refine ⟨fun e => ⟨y,e,rfl⟩,?_⟩
    rintro ⟨z,hz,h⟩
    exact k y z h.symm hz
  have h : IsClopen (π ⁻¹' S) := he.symm ▸ (hc.preimage ConnectedComponents.continuous_coe)
  exact ⟨c.isClosed_preimage.mp h.1,c.isOpen_preimage.mp h.2⟩

theorem component_chain {π : Y → X} (c : Topology.IsQuotientMap π)
    [Finite (ConnectedComponents Y)] {r : X → X → Prop}
    (k : ∀ y z : Y, ConnectedComponents.mk y = ConnectedComponents.mk z → r (π y) (π z))
    (l : ∀ x v : X, r x v → x ∈ connectedComponent v) (x v : X) :
    x ∈ connectedComponent v ↔ Relation.ReflTransGen r x v := by
  constructor
  · intro h
    have b : IsClopen {t | Relation.ReflTransGen r t v} :=
      clopen_of_saturated c _ fun y z e hz => Relation.ReflTransGen.head (k y z e) hz
    exact b.connectedComponent_subset (x := v) Relation.ReflTransGen.refl h
  intro h
  rw [← ConnectedComponents.coe_eq_coe']
  induction h with
  | refl => rfl
  | tail _ e ih => exact ih.trans (ConnectedComponents.coe_eq_coe'.mpr (l _ _ e))
end Oka.Grauert.Normalize
