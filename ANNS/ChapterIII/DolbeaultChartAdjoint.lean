module

public import ANNS.ChapterIII.DolbeaultChartFirst

/-! # ANNS III.2.120. The first order symbol of the formal adjoint -/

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

def stars (G : BaseMetric Ω) (r : ℕ) := Natural.star.column G r

theorem stars_scale (G : BaseMetric Ω) (f : Scalar Ω) (u : Column Ω r) :
    stars G r (scale f u) = scale f (stars G r u) :=
  funext fun l ↦ Natural.star.linear G f (u l)

theorem stars_value (G : BaseMetric Ω) (hz : z ∈ Ω) (u : Column Ω r) (l : Fin r) :
    value z (stars G r u) l = metricHodge (G.m z) (value z u l) :=
  Natural.star.local_apply G (u l) hz

def daggerFirst (G : BaseMetric Ω) (Γ : Square Ω r) : First Ω r where
  act := (stars G r).comp ((holOp Γ).comp (stars G r))
  coeff i := (stars G r).comp ((wedge .hol i).comp (stars G r))
  product f u := by
    simp only [LinearMap.comp_apply,stars_scale]
    rw [show holOp Γ (scale f (stars G r u)) = _ from (holFirst Γ).product _ _,
      map_add,map_sum,stars_scale]
    simp only [stars_scale]
    rfl

end LaplaceChart

end DisplayProbe

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
