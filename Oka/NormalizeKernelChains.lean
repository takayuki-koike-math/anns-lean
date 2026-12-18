module

public import Oka.NormalizeKernelIntersection
public import Oka.NormalizeQuotientComponents

/-! The components of the actual fibre are calculated by finite chains of stalk kernels. -/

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

/-- Two points of a fibre share a minimal prime of the original stalk above
their local pullback kernels. -/
def CommonPrime (u : Grauert.Map B A j) (y v : Fiber j p) : Prop :=
  ∃ P ∈ minimalPrimes (baseStalk A p), fibreKernel u y ≤ P ∧ fibreKernel u v ≤ P

namespace IsModification

include h

theorem sourceFibre_quotient (p : X) : Topology.IsQuotientMap (sourceFibre B j p) := by
  have : CompactSpace (Fiber (projection B ≫ j) p) := isCompact_iff_compactSpace.mp
    (h.normalize_source.proper.isCompact_preimage (isCompact_singleton (x := p)))
  exact (sourceFibre_cont B j p).isClosedMap.isQuotientMap (sourceFibre_cont B j p)
    (sourceFibre_onto h.source j p)

theorem common_of_upstairs (y z : Fiber (projection B ≫ j) p)
    (e : ConnectedComponents.mk y = ConnectedComponents.mk z) :
    CommonPrime u (sourceFibre B j p y) (sourceFibre B j p z) := by
  let b := h.coverBranches p (ConnectedComponents.mk z)
  refine ⟨branchIdeal b,branch_minimal h.target b,?_,?_⟩
  · apply (h.kernel_le_branch _ b).mpr
    exact ⟨⟨y.val,rfl⟩,congrArg (h.coverBranches p) e⟩
  exact (h.kernel_le_branch _ b).mpr ⟨⟨z.val,rfl⟩,rfl⟩

theorem same_of_common_prime (y z : Fiber j p) (e : CommonPrime u y z) :
    y ∈ connectedComponent z := by
  obtain ⟨P,hp,i,k⟩ := e
  obtain ⟨w,rfl⟩ := minimal_branch h.target hp
  exact h.component_of_common y z i k

/-- The intrinsic criterion does not require normality, local irreducibility,
or finiteness of the modification. -/
theorem same_iff_chain (y z : Fiber j p) :
    y ∈ connectedComponent z ↔ Relation.ReflTransGen (CommonPrime u) y z := by
  have : Finite (Points A p) := ((finite_over h.target).finite p).to_subtype
  have : Finite (ConnectedComponents (Fiber (projection B ≫ j) p)) :=
    Finite.of_injective _ (h.coverBranches p).injective
  exact component_chain (h.sourceFibre_quotient p) h.common_of_upstairs h.same_of_common_prime y z

theorem connected_iff_chains :
    _root_.IsConnected (Fiber j p) ↔ ∀ y z : Fiber j p, Relation.ReflTransGen (CommonPrime u) y z := by
  constructor
  · intro k y z
    exact (h.same_iff_chain y z).mp (ConnectedComponents.coe_eq_coe'.mp
      (((preconnected_iff_components _).mp k.2).elim _ _))
  intro k
  refine ⟨h.onto p,(preconnected_iff_components _).mpr ⟨?_⟩⟩
  intro s t
  obtain ⟨y,rfl⟩ := ConnectedComponents.surjective_coe s
  obtain ⟨z,rfl⟩ := ConnectedComponents.surjective_coe t
  exact ConnectedComponents.coe_eq_coe'.mpr ((h.same_iff_chain y z).mpr (k y z))

end IsModification
end Oka.Grauert.Normalize
