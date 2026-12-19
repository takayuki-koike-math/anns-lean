module

public import ANNS.ChapterIII.DolbeaultChartFirst

/-! # ANNS III.2.120. The full second-order jet of an anticommutator -/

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

namespace First
variable (S T : First Ω r)

def orderOne (i : Fin (m*2)) (u : Column Ω r) :=
  S.coeff i (T.act u) + S.act (T.coeff i u)

theorem compose (f : Scalar Ω) (u : Column Ω r) :
    S.act (T.act (scale f u)) = scale f (S.act (T.act u)) +
      ∑ i, scale (derivR i f) (S.orderOne T i u) +
      ∑ j, ∑ i, scale (derivR i (derivR j f)) (S.coeff i (T.coeff j u)) := by
  rw [T.product,map_add,map_sum]
  simp only [S.product,orderOne,map_add,Finset.sum_add_distrib]
  abel

def sq (u : Column Ω r) := S.act (T.act u) + T.act (S.act u)
def low (i : Fin (m*2)) (u : Column Ω r) := S.orderOne T i u + T.orderOne S i u
def high (i j : Fin (m*2)) (u : Column Ω r) :=
  S.coeff i (T.coeff j u) + T.coeff i (S.coeff j u)

theorem sq_scale (f : Scalar Ω) (u : Column Ω r) :
    S.sq T (scale f u) = scale f (S.sq T u) +
      ∑ i, scale (derivR i f) (S.low T i u) +
      ∑ j, ∑ i, scale (derivR i (derivR j f)) (S.high T i j u) := by
  rw [sq,S.compose,T.compose]
  simp only [sq,low,high,map_add,Finset.sum_add_distrib]
  abel

end First

end LaplaceChart

end DisplayProbe

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
