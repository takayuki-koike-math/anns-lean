module

public import ANNS.Riemann.BandDisc
public import Mathlib.Topology.UnitInterval

/-! # Subdividing boundaries at a common finite set of marks -/

@[expose] public section
open Set
namespace ANNS.Riemann
variable {X : Type*} [TopologicalSpace X]

/-- An embedded closed arc whose only marked points are its two endpoints. -/
def IsMarkedArc (M L : Set X) : Prop :=
  ∃ γ : unitInterval → X, Continuous γ ∧ Function.Injective γ ∧ range γ = L ∧
    ∀ t, γ t ∈ M ↔ t = 0 ∨ t = 1

/-- A subdivision of the boundary by marked arcs. -/
structure BoundaryPartition (V M : Set X) (B : Set (Set X)) : Prop where
  finite : B.Finite
  arc : ∀ L ∈ B, IsMarkedArc M L
  cover : ⋃₀ B = frontier V
  meet : ∀ L ∈ B, ∀ J ∈ B, L ≠ J → L ∩ J ⊆ M

end ANNS.Riemann
