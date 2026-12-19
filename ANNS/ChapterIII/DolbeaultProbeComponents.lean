module

public import ANNS.ChapterIII.DolbeaultProbeCoordinates

/-! # ANNS III.2.120. Coordinates of the probe and arbitrary global columns -/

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
def detect (i : Rows a p q) (y : Paired.Model a.val.dim) : D.Global p q →ₗ[ℂ] ℂ :=
  (coord (relabel a.val.dim r p q i)).comp
    ((value (Paired.join a.val.dim y)).comp (columnAt D a))

theorem detect_inject (i j : Rows a p q) (ψ : RTest a.val.domain)
    {y : Paired.Model a.val.dim} (hy : y ∈ Domain a) :
    detect D a i y (inject D a j ψ) = if i = j then ψ y else 0 := by
  change coord _ (value _ (columnAt D a (inject D a j ψ))) = _
  rw [inject_column,value_scale,value_basis (show Paired.join _ y ∈ a.val.domain from hy),
    multiplier_apply,map_smul,coord_unit]
  simp

omit [T2Space X]

theorem expand_column (v : D.Global p q) {z : H a.val.dim} (hz : z ∈ a.val.domain) :
    vector (fun i : Slot a.val.dim r p q ↦ coord i (value z (columnAt D a v))) =
      value z (columnAt D a v) :=
  expand fun i ↦ evaluate_type ((D.readForm p q v).property.2 a.val a.property i) hz

theorem column_eq (u v : D.Global p q)
    (he : ∀ i : Rows a p q, EqOn (fun y ↦ detect D a i y u)
      (fun y ↦ detect D a i y v) (Domain a)) :
    columnAt D a u = columnAt D a v := by
  apply value_ext
  intro z hz
  rw [← expand_column D a u hz,← expand_column D a v hz]
  apply congrArg vector
  funext l
  obtain ⟨i,rfl⟩ := (relabel a.val.dim r p q).surjective l
  have h := he i (in_real hz)
  simp only [detect,LinearMap.comp_apply,LocalDolbeault.J,ContinuousLinearEquiv.apply_symm_apply] at h
  exact h

theorem outside (v : D.Global p q) (hv : Supported (mixed D p q v) K)
    (hx : x ∈ a.val.base) (hn : x ∉ K) (i : Fin r) :
    Form.point (D.readForm p q v) a.val x i = 0 := by
  rw [column_point D a _ hx]
  exact congrFun (hv a ⟨_,a.val.to_domain hx⟩
    (by change a.val.e.symm (a.val.e x) ∉ K; rwa [a.val.e.left_inv (a.val.source hx)])) i

end DisplayProbe.LaplaceChart

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
