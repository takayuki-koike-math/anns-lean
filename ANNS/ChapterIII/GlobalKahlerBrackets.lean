module

public import ANNS.ChapterIII.NormalDisplayTest
public import ANNS.ChapterIII.NormalConnectionBrackets

/-! # ANNS III.2.106. The two lowering commutators in (179), globally and on each open set -/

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

open Complex NormalCoordinates

theorem lower_hol (hg : g.Kahler) (U : Opens X) :
    lowerE g P U * hol h U - hol h U * lowerE g P U = Complex.I • antiDag g h U := by
  apply LinearMap.ext
  intro v
  apply normal_test g h hg
  intro a h0 hn i
  let G := a.val.baseMetric g
  let M := h.Γ a.val
  let u := v.val a
  let B := Natural.down.column G r
  let S := Natural.star.column G r
  change Bidegree.evaluate a.val.domain 0 ((B (holOp M u) i) - holOp M (B u) i) =
    Bidegree.evaluate a.val.domain 0 (Complex.I • S (holOp M (S u)) i)
  rw [map_sub,map_smul]
  exact normal_hol h0 hn (h.gamma_type a.val) u i

theorem lower_anti (h : P.Metric) (hg : g.Kahler) (U : Opens X) :
    lowerE g P U * anti P U - anti P U * lowerE g P U = (-Complex.I) • holDag g P U := by
  apply LinearMap.ext
  intro v
  apply normal_test g h hg
  intro a h0 hn i
  let G := a.val.baseMetric g
  let D := WithFrame.component a.val.domain r Side.anti
  let u := v.val a
  let B := Natural.down.column G r
  let S := Natural.star.column G r
  change Bidegree.evaluate a.val.domain 0 ((B (D u) i) - D (B u) i) =
    Bidegree.evaluate a.val.domain 0 ((-Complex.I) • S (D (S u)) i)
  rw [map_sub,map_smul]
  exact normal_anti h0 hn u i

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
