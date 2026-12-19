module

public import ANNS.ChapterIII.DolbeaultChartCovector

/-! # ANNS III.2.120. The leading part is a negative real scalar on every column -/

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

open scoped InnerProductSpace

namespace DisplayProbe

open TensorProduct


open scoped SchwartzMap
open Friedrichs LineDeriv
variable {a : P.Inside ⊤}

namespace LaplaceChart
open Wirtinger Paired
variable {Ω : Opens (H m)} {z : H m} {i j : Fin (m*2)}
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

open ANNS.EllipticLocal ANNS.CoordinatePDE ANNS.SmoothPartials ANNS.SmoothFields
open LocalDolbeault
set_option backward.defeqAttrib.useBackward true

theorem leading_scalar (G : BaseMetric Ω) (Γ : Square Ω r) (hz : z ∈ Ω)
    {ξ : Model m} (hξ : ξ ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : Column Ω r,
      value z (∑ j, ∑ i, (realCovector ξ i * realCovector ξ j) •
        (daggerFirst G Γ).high (antiFirst Ω r) i j u) = (-(c : ℂ)) • value z u := by
  obtain ⟨B,hB,e⟩ := formula_97 (G.pos z hz)
  have hd := (realLinear ξ).differentiableAt (x := z)
  refine ⟨_,real_symbol_positive hB hd (realLinear_nonzero hξ z),fun u ↦ ?_⟩
  rw [total_high,map_add]
  funext l
  rw [Pi.add_apply,value_dagger G Γ hz hd (realLinear_value ξ z),
    value_anti hz hd (realLinear_value ξ z),value_anti hz hd (realLinear_value ξ z),
    value_dagger G Γ hz hd (realLinear_value ξ z),laplace_symbol e,Pi.smul_apply,
    neg_smul,neg_smul,Complex.coe_smul]

end LaplaceChart

end DisplayProbe

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
