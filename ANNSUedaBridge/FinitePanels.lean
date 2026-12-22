module

public import ANNSUedaBridge.CompactFrechet
public import ANNSUedaBridge.AutomaticContinuity

/-! # ANNS IV.2.27. Finite open covers of neighborhoods and the induced trace. -/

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

open scoped Manifold ContDiff
open Functions
variable {X : Type} [TopologicalSpace X] {C : Set X}

/-- A finite open cover of some neighborhood of C. The patches need not be Stein.
The ambient space need not admit a countable basis away from the patches. -/
structure Panels (C : Set X) where
  size : ℕ
  patch : Fin size → Opens X
  small : ∀ i,SecondCountableTopology (patch i)
  covers : ∀ x ∈ C,∃ i,x ∈ patch i

namespace Panels

theorem countable_sub {U V : Opens X} (h : U ≤ V) (hc : SecondCountableTopology V) :
    SecondCountableTopology U := by
  let j : U → V := fun x => ⟨x.val,h x.property⟩
  have e : IsEmbedding j :=
    IsEmbedding.subtypeVal.of_comp_iff.mp (show IsEmbedding ((Subtype.val : V → X) ∘ j)
      from IsEmbedding.subtypeVal)
  exact e.secondCountableTopology

variable (D : Panels C)

def trace (i : Fin D.size) : Opens C :=
  ⟨Subtype.val ⁻¹' D.patch i,(D.patch i).isOpen.preimage continuous_subtypeVal⟩

theorem total : iSup D.trace = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨i,hi⟩ := D.covers x x.property
  exact (le_iSup D.trace i) hi

scoped instance countable (i : Fin D.size) : SecondCountableTopology (D.patch i) := D.small i

scoped instance intersection (i j : Fin D.size) :
    SecondCountableTopology ↥(D.patch i ⊓ D.patch j : Opens X) :=
  countable_sub inf_le_left (D.small i)

end Panels

end
end ANNS.ChapterIV.JetTopology
