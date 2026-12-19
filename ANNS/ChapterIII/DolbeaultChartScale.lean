module

public import ANNS.ChapterIII.DolbeaultRealAxes
public import ANNS.ChapterIII.ColumnCoordinates
public import ANNS.ChapterIII.ChernLeibniz

/-! # ANNS III.2.120. Scalar multiplication, evaluation, and constant wedge operators -/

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

def value (z : H m) : Column Ω r →ₗ[ℂ] Coeff m r :=
  LinearMap.pi fun i ↦ (Bidegree.evaluate Ω z).comp (LinearMap.proj i)

theorem value_ext {u v : Column Ω r} (e : ∀ z ∈ Ω, value z u = value z v) : u = v :=
  funext fun i ↦ Bidegree.evaluate_ext fun z hz ↦ congrFun (e z hz) i

def scale (f : Scalar Ω) : Module.End ℂ (Column Ω r) where
  toFun := front (WithFrame.Connection.scalar Ω f)
  map_add' u v := funext fun l ↦ mul_add _ (u l) (v l)
  map_smul' c u := funext fun l ↦ mul_smul_comm c _ (u l)

theorem value_scale (f : Scalar Ω) (u : Column Ω r) (z : H m) :
    value z (scale f u) = f.val z • value z u := by
  funext l
  change Bidegree.evaluate Ω z (WithFrame.Connection.scalar Ω f * u l) =
    f.val z • Bidegree.evaluate Ω z (u l)
  rw [wedge_eval,scalar_eval,smul_mul_assoc,one_mul]

def wedge (t : Side) (i : Fin (m*2)) : Module.End ℂ (Column Ω r) where
  toFun := front ((1 : Scalar Ω) ⊗ₜ[ℂ] wedgeLetter t ((label m).symm i))
  map_add' u v := funext fun l ↦ mul_add _ (u l) (v l)
  map_smul' c u := funext fun l ↦ mul_smul_comm c _ (u l)

theorem value_wedge (hz : z ∈ Ω) (t : Side) (i : Fin (m*2)) (u : Column Ω r) :
    value z (wedge t i u) = wedgeR t i (value z u) := by
  funext l
  change Bidegree.evaluate Ω z (((1 : Scalar Ω) ⊗ₜ[ℂ] wedgeLetter t ((label m).symm i)) * u l)
    = wedgeLetter t ((label m).symm i) * Bidegree.evaluate Ω z (u l)
  rw [wedge_eval,evaluate_basic,show (1 : Scalar Ω).val z = 1 from one_value hz,one_smul]

def derivR (i : Fin (m*2)) (f : Scalar Ω) := direction Ω (axisR i) f

theorem derivR_eq (hz : z ∈ Ω) (f : Scalar Ω) (i : Fin (m*2)) :
    (derivR i f).val z = fderiv ℝ f.val z (axisR i) :=
  (direction_eq f _ hz).eq_of_nhds

end LaplaceChart

end DisplayProbe

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
