module

public import Oka.NormalizeSourceComponents

/-! Components of arbitrary modifications are quotients of the original analytic branches. Connectedness over domain stalks. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Second FiniteMap
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {r s : Y → ℂ}
variable {j : TopCat.of Y ⟶ TopCat.of X} {q : Y}
variable {u : Grauert.Map B A j}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (h : IsModification u)

namespace IsModification

def coverBranches (p : X) :
    ConnectedComponents (Fiber (projection B ≫ j) p) ≃ Points A p := by
  have := second h.source
  exact h.normalize_source.componentsEquiv (normal h.source) p

def branchComponent (p : X) :
    Points A p → ConnectedComponents (Fiber j p) :=
  sourceComponents B j p ∘ (h.coverBranches p).symm

theorem branchComponent_mk (y : Fiber (projection B ≫ j) p) :
    h.branchComponent p (h.coverBranches p (ConnectedComponents.mk y)) =
      ConnectedComponents.mk (sourceFibre B j p y) := by
  rw [branchComponent,Function.comp_apply,Equiv.symm_apply_apply,sourceComponents_mk]

theorem branchComponent_onto (p : X) : Function.Surjective (h.branchComponent p) :=
  (sourceComponents_onto h.source j p).comp (h.coverBranches p).symm.surjective

include h

theorem components_le (p : X) :
    Nat.card (ConnectedComponents (Fiber j p)) ≤ (minimalPrimes (baseStalk A p)).ncard := by
  have : Finite (Points A p) := ((finite_over h.target).finite p).to_subtype
  exact (Nat.card_le_card_of_surjective _ (h.branchComponent_onto p)).trans_eq
    (Nat.card_congr (minimalEquiv h.target p))

/-- The connectedness theorem over a locally irreducible point requires
no normality of either space. -/
theorem connected_of_domain (d : IsDomain (baseStalk A p)) :
    _root_.IsConnected (Fiber j p) := by
  have := (single_iff_domain h.target).mpr d
  exact ⟨h.onto p,(preconnected_iff_components _).mpr (h.branchComponent_onto p).subsingleton⟩

end IsModification
end Oka.Grauert.Normalize
