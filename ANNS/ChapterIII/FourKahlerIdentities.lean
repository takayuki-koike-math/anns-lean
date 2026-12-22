module

public import ANNS.ChapterIII.GlobalStarExchange

/-! # ANNS III.2.106. The four Kähler commutation identities in (179) -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

variable (P) (U : Opens X)

variable {P U}
open MeasureTheory HodgeVolume
variable {K : Set X}

variable (h : P.Metric)

open NormalCoordinates

theorem raise_hol (hg : g.Kahler) (U : Opens X) :
    antiDag g h U * wedgeE g P U - wedgeE g P U * antiDag g h U = Complex.I • hol h U :=
  dual_bracket (starE g P U) _ _ _ Complex.I (star_up g) (star_down g) (hol_odd g h)
    (lower_hol g h hg U)

theorem raise_anti (h : P.Metric) (hg : g.Kahler) (U : Opens X) :
    holDag g P U * wedgeE g P U - wedgeE g P U * holDag g P U = (-Complex.I) • anti P U :=
  dual_bracket (starE g P U) _ _ _ (-Complex.I) (star_up g) (star_down g) (anti_odd g)
    (lower_anti g h hg U)

/-- ANNS (179), with the order of the four identities as on p.460. -/
theorem formula_179 (hg : g.Kahler) (U : Opens X) :
    antiDag g h U * wedgeE g P U - wedgeE g P U * antiDag g h U = Complex.I • hol h U ∧
    lowerE g P U * anti P U - anti P U * lowerE g P U = (-Complex.I) • holDag g P U ∧
    holDag g P U * wedgeE g P U - wedgeE g P U * holDag g P U = (-Complex.I) • anti P U ∧
    lowerE g P U * hol h U - hol h U * lowerE g P U = Complex.I • antiDag g h U :=
  ⟨raise_hol g h hg U,lower_anti g h hg U,raise_anti g h hg U,lower_hol g h hg U⟩

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
