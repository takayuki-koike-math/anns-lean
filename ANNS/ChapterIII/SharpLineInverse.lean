module

public import ANNS.ChapterIII.CurvatureInverseBound
public import ANNS.ChapterIII.SharpLineLower

/-! # ANNS III.2.109. Formula (184) for the operator and its inverse in every fibre -/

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
    [TopologicalSpace (TotalSpace (H 1) V)]

namespace Presentation

variable (P : Presentation A V 1)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

open MeasureTheory HodgeVolume
open scoped InnerProductSpace

variable (h : P.Metric)
set_option backward.defeqAttrib.useBackward true

theorem formula_184 (e : q ≤ n) (hq : 0 < q) (hp : h.IsPositive) (x : X)
    (v : Fibre g h n q x) :
    let c := gammaSum g h e x
    0 < c ∧ c * ‖v‖ ^ 2 ≤ (⟪v,atA g h n q x v⟫_ℂ).re ∧
      (⟪inverseA g h (top_positive g h e hq hp) x v,v⟫_ℂ).re ≤ c⁻¹ * ‖v‖ ^ 2 := by
  have hc := gammaSum_positive g h ((positive_iff_displays h).mp hp) e hq x
  refine ⟨hc,bounds_fibre g h (top_bounds g h e) _ _,?_⟩
  rw [inv_mul_eq_div]
  exact bounds_inverse g h (top_bounds g h e) (top_positive g h e hq hp) x hc v

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
