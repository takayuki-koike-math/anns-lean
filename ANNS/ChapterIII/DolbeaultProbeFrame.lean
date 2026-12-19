module

public import ANNS.ChapterIII.DolbeaultProbeExtension

/-! # ANNS III.2.120. A linear coordinate probe and its values on every overlap -/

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
variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]


set_option backward.defeqAttrib.useBackward true
open GraphCore L2Existence
open scoped LinearPMap

open DisplayProbe
set_option maxRecDepth 4096

open scoped ENNReal
set_option maxHeartbeats 2100000

open FormTopology Dolbeault
variable [CompactSpace X] (D : Cover P) (p q : ℕ)

namespace DisplayProbe.LaplaceChart
open LocalDolbeault TensorProduct ANNS.EllipticLocal
variable {p q} (a : P.Inside ⊤) (l : Slot a.val.dim r p q) (φ : Bidegree.Test a.val.domain)
omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]

omit [CompactSpace X]

def piece : P.Form ⊤ p q := (piece_exists a l φ).choose

def frameValue (c : P.Display) (x : X) (i : Fin r) : Bidegree.Alg c.dim :=
  if x ∈ a.val.base then
    ∑ j, c.coefficient a.val i j x •
      Bidegree.back (Jacobian.hol (c.coords a.val) (c.e x)) (unit l j)
  else 0

theorem piece_point (c : P.Display) (hx : x ∈ c.base) (i : Fin r) :
    Form.point (piece a l φ) c x i = φ (a.val.e x) • frameValue a l c x i := by
  rw [piece,(piece_exists a l φ).choose_spec c x hx,zeroValues,frameValue]
  split
  · rename_i hy
    rw [Form.point_change _ c a.val hx hy hy,Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [point_localPiece a l φ hy,map_smul,smul_comm]
  · rw [smul_zero]

theorem piece_here (hx : x ∈ a.val.base) (i : Fin r) :
    Form.point (piece a l φ) a.val x i = φ (a.val.e x) • unit l i := by
  rw [piece,(piece_exists a l φ).choose_spec a.val x hx,zeroValues,
    ite_eq_left hx,point_localPiece a l φ hx]

def probeLM : Bidegree.Test a.val.domain →ₗ[ℂ] P.Form ⊤ p q where
  toFun := piece a l
  map_add' ψ χ := Form.point_ext fun c y hy _ i ↦ by
    rw [Form.point_add,piece_point a l _ c hy,piece_point a l _ c hy,piece_point a l _ c hy]
    exact add_smul (ψ _) (χ _) _
  map_smul' t ψ := Form.point_ext fun c y hy _ i ↦ by
    rw [RingHom.id_apply,Form.point_smul,piece_point a l _ c hy,piece_point a l _ c hy]
    exact mul_smul t (ψ _) _

end DisplayProbe.LaplaceChart

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
