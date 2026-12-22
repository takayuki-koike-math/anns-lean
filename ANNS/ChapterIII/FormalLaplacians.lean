module

public import ANNS.ChapterIII.AdjointBidegrees
public import ANNS.ChapterIII.ChernCurvatureTensor

/-! # ANNS III.2.106. The two Laplacians in (176) and the curvature action on mixed forms -/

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

def box (g : Fundamental.Metric b) (h : P.Metric) (U : Opens X) : Module.End ℂ (P.MixedForm U) :=
  anti P U * antiDag g h U + antiDag g h U * anti P U

def boxPrime (g : Fundamental.Metric b) (h : P.Metric) (U : Opens X) : Module.End ℂ (P.MixedForm U) :=
  hol h U * holDag g P U + holDag g P U * hol h U

/-- The zeroth-order curvature operator, using the actual Chern tensor of (148). -/
def nakano (g : Fundamental.Metric b) (h : P.Metric) (U : Opens X) : Module.End ℂ (P.MixedForm U) :=
  (Complex.I • (h.Θ U).wedge) * lowerE g P U - lowerE g P U * (Complex.I • (h.Θ U).wedge)

theorem formula_176 (u : P.MixedForm U) :
    box g h U u = anti P U (antiDag g h U u) + antiDag g h U (anti P U u) ∧
    boxPrime g h U u = hol h U (holDag g P U u) + holDag g P U (hol h U u) :=
  ⟨rfl,rfl⟩

theorem hol_square (U : Opens X) : hol h U * hol h U = 0 := by
  apply LinearMap.ext
  intro u
  exact Subtype.ext (funext fun a ↦ holOp_square (h.unit a.val) (u.val a))

theorem anti_square (P : Presentation A V r) (U : Opens X) :
    anti P U * anti P U = 0 := by
  apply LinearMap.ext
  intro u
  exact Subtype.ext (funext fun a ↦ component_twice .anti (u.val a))

theorem curvature_bracket (U : Opens X) :
    (h.Θ U).wedge = hol h U * anti P U + anti P U * hol h U := by
  have he : (h.Θ U).wedge = h.connection.D U * h.connection.D U :=
    LinearMap.ext fun v ↦ (h.square v).symm
  rw [he,mixed_decomposition,mul_add,add_mul,add_mul,hol_square,anti_square,
    zero_add,add_zero,add_comm]

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
