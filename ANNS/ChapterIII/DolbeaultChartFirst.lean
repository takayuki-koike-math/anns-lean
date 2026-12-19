module

public import ANNS.ChapterIII.DolbeaultChartScale

/-! # ANNS III.2.120. First-order product rules in the frame -/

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

/-- A differential operator with its commutators against the real coordinate functions. -/
structure First (Ω : Opens (H m)) (r : ℕ) where
  act : Module.End ℂ (Column Ω r)
  coeff : Fin (m*2) → Module.End ℂ (Column Ω r)
  product : ∀ (f : Scalar Ω) (u : Column Ω r), act (scale f u) =
    scale f (act u) + ∑ i, scale (derivR i f) (coeff i u)

theorem component_scale (t : Side) (f : Scalar Ω) (u : Column Ω r) :
    component Ω r t (scale f u) =
      scale f (component Ω r t u) + ∑ i : Fin (m*2), scale (derivR i f) (wedge t i u) := by
  apply value_ext
  intro z hz
  rw [map_add,map_sum,value_scale]
  simp only [value_scale,value_wedge hz,derivR_eq hz,← real_principal]
  funext l
  rw [Pi.add_apply,Pi.smul_apply,principal_apply f t hz]
  change Bidegree.evaluate Ω z (onForms Ω t (WithFrame.Connection.scalar Ω f * u l)) =
    f.val z • Bidegree.evaluate Ω z (onForms Ω t (u l)) + _
  rw [partial_wedge t (scalar_degree f),Nat.add_zero,pow_zero,one_smul,
    map_add,wedge_eval,wedge_eval,scalar_eval,smul_mul_assoc,one_mul,add_comm]
  rfl

def antiFirst (Ω : Opens (H m)) (r : ℕ) : First Ω r where
  act := component Ω r .anti
  coeff := wedge .anti
  product := component_scale .anti

def holFirst (Γ : Square Ω r) : First Ω r where
  act := holOp Γ
  coeff := wedge .hol
  product f u := by
    rw [holOp_apply,holOp_apply,component_scale,add_right_comm,map_add]
    rw [show Γ *ᵥ scale f u = scale f (Γ *ᵥ u) by
      change Γ *ᵥ front (WithFrame.Connection.scalar Ω f) u =
        front (WithFrame.Connection.scalar Ω f) (Γ *ᵥ u)
      funext l
      simp only [front,mulVec,dotProduct,Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← mul_assoc,← scalar_comm,mul_assoc]]

end LaplaceChart

end DisplayProbe

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
