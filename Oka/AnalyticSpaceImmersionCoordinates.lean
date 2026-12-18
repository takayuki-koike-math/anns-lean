module

public import Oka.AnalyticSpaceImmersionCriterion
public import Oka.ForsterCoordinates
public import Oka.AnalyticSpaceCoordinatesMorphism

/-! Affine maps containing functions that generate the maximal ideals after centering are unramified. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein StalkRing RegularSequence ComplexStalk StalkModule
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]

namespace Coordinates

omit [Fintype J] in
theorem unramified (s : I → Coeff X.R ⊤) (i : J → I)
    (x : X) (h : Forster.First.CoordinatesAt (s ∘ i) x) :
    UnramifiedAt (morphism s) x := by
  apply unramified_of_functions (morphism s) x (fun j => axis (base s x) (i j))
  refine Eq.trans h (congrArg Ideal.span (congrArg Set.range ?_))
  funext j
  exact congrArg (fun u => u - X.scalarAt x (X.residue x u))
    (morphism_axes s x (i j)).symm

omit [Fintype J] in
theorem closed_of_coordinates (s : I → Coeff X.R ⊤) (i : J → I)
    (e : Topology.IsClosedEmbedding (morphism s).base)
    (h : ∀ x, Forster.First.CoordinatesAt (s ∘ i) x) :
    ClosedImmersion (morphism s) :=
  (closed_immersion_iff _).mpr ⟨e,fun x => unramified s i x (h x)⟩

end Coordinates
end Oka.Grauert.AnalyticSpace
