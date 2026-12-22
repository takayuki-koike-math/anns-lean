module

public import ANNS.ChapterIII.FormalLaplacians
public import ANNS.ChapterIII.FourKahlerIdentities
public import ANNS.ChapterIII.NakanoAlgebra

/-! # ANNS III.2.106. Bochner–Kodaira–Nakano identity for the smooth Laplacians -/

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

/-- Formula (177), as an equality of operators, without a support condition. -/
theorem formula_177 (hg : g.Kahler) (U : Opens X) :
    box g h U = boxPrime g h U + nakano g h U :=
  nakano_algebra (hol h U) (anti P U) (lowerE g P U) (antiDag g h U)
    (holDag g P U) (h.Θ U).wedge (curvature_bracket h U)
    (lower_hol g h hg U) (lower_anti g h hg U)

theorem nakano_action (u : P.MixedForm U) :
    nakano g h U u =
      Complex.I • ((h.Θ U).wedge (lowerE g P U u) - lowerE g P U ((h.Θ U).wedge u)) := by
  change Complex.I • (h.Θ U).wedge (lowerE g P U u) -
    lowerE g P U (Complex.I • (h.Θ U).wedge u) = _
  rw [map_smul,smul_sub]

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
