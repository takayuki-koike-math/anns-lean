module

public import Oka.VariationIdentity

/-! The usual holomorphic local rings of finite-dimensional complex manifolds are domains. The nonempty connected open sets are analytically irreducible. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Variation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Coordinate RegularSequence ManifoldBase ComplexStalk StalkRing StalkModule Flatness AnalyticSets
variable {Y : Type} [TopologicalSpace Y] (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
variable [FiniteDimensional ℂ E] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y]
variable (D : Opens Y) (p : D)

theorem domain_at : DomainAt (unthick (manifold E D)) p := by
  let _ := StalkRing.ring (unthick (manifold E D)) p
  let x : domain E D p := ⟨p,mem_domain E D p⟩
  let e := (StalkRing.fromOpen (manifold E D).R (domain E D p) x).symm.trans
    (Coordinate.stalkEquiv (chart E D p) x)
  exact e.injective.isDomain e

variable [T2Space Y] [SecondCountableTopology D]

theorem manifold_irreducible [ConnectedSpace D] :
    Irreducible (manifold E D) univ := by
  let _ := ChartedSpace.locallyCompactSpace E D
  exact irreducible (finite_model_atlas E D) (domain_at E D)
end Oka.Grauert.Variation
