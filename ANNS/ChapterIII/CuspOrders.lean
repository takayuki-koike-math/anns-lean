module

public import ANNS.ChapterIII.CuspEquations

/-! # ANNS III.2.73. The three multiplicities as orders in the actual local rings. -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Surface

open LocRingSpC Atlas PointBlowup Modification Resolution

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {M : Atlas X} {N : Atlas Y}

namespace Cusp

open PlaneCusp Panel Principal Cartier Cartier.Pullback LocalEquation Fractions Twist
open ANNS.ChapterIII.VanishingOrder
open scoped ENat

attribute [local instance] Center.separated Center.countable

theorem ord_mul (s t : Panel.Sec Node.A) :
    Panel.ord (s*t) = Panel.ord s + Panel.ord t := by
  rw [Panel.ord,map_mul,pointOrder_mul Node.A.manifold]

theorem ord_pow (s : Panel.Sec Node.A) (d : ℕ) :
    Panel.ord (s ^ d) = d • Panel.ord s := by
  rw [Panel.ord,map_pow,pointOrder_pow Node.A.manifold]

theorem second_order : Panel.ord y₀ = 1 := Plane.line_order

theorem tangent_order :
    pointOrder (globalGerm A₀.up.object A₁.origin F₁) = 3 := by
  rw [A₁.order_in_chart F₁ (s := x₀ ^ 2 * (y₀ ^ 2 - x₀)) (by
    intro z
    rw [uv,map_mul,map_pow,map_sub,map_pow,axis_value,axis_value])]
  change Panel.ord _ = _
  rw [ord_mul,
    ord_pow,first_order,graph_order (by decide),nsmul_one]
  rfl

theorem triple_order :
    pointOrder (globalGerm A₁.up.object A₂.origin F₂) = 6 := by
  have hg := graph_order (k := 1) (by decide)
  rw [pow_one] at hg
  refine (A₂.order_in_chart F₂ (s := x₀ ^ 2 * y₀ ^ 3 * (y₀ - x₀)) ?_).trans ?_
  · intro z
    rw [ab,map_mul,map_mul,map_pow,map_pow,map_sub,axis_value,axis_value]
  change Panel.ord _ = _
  rw [ord_mul,ord_mul,ord_pow,ord_pow,first_order,second_order,hg,nsmul_one,nsmul_one]
  rfl

theorem coefficients :
    pointOrder (globalGerm plane A₀.origin equation) = 2 ∧
      pointOrder (globalGerm A₀.up.object A₁.origin F₁) = 3 ∧
      pointOrder (globalGerm A₁.up.object A₂.origin F₂) = 6 :=
  ⟨order_origin,tangent_order,triple_order⟩

end Cusp

end Surface

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
