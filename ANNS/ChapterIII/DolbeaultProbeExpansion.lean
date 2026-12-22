module

public import ANNS.ChapterIII.DolbeaultProbeComponents
public import ANNS.ChapterIII.DolbeaultProbeBox

/-! # ANNS III.2.120. Finite expansion into coordinate probes with a common carrier -/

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
omit [T2Space X] in
theorem display_ext {u v : D.Global p q} (hk : K ⊆ a.val.base)
    (hu : Supported (mixed D p q u) K) (hv : Supported (mixed D p q v) K)
    (he : ∀ i : Rows a p q, EqOn (fun y ↦ detect D a i y u)
      (fun y ↦ detect D a i y v) (Domain a)) : u = v := by
  apply (D.readForm p q).injective
  apply Form.point_ext
  intro c y hy _ i
  by_cases ha : y ∈ a.val.base
  · rw [Form.point_change _ c a.val hy ha trivial,Form.point_change _ c a.val hy ha trivial]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [column_point D a u ha,column_point D a v ha,column_eq D a _ _ he]
  · have hn : y ∉ K := fun hh ↦ ha (hk hh)
    rw [outside D ⟨c,le_top⟩ u hu hy hn,outside D ⟨c,le_top⟩ v hv hy hn]

def assemble (ψ : Rows a p q → RTest a.val.domain) : D.Global p q :=
  ∑ i, inject D a i (ψ i)

theorem detect_assemble (ψ : Rows a p q → RTest a.val.domain)
    {y : Paired.Model a.val.dim} (hy : y ∈ Domain a) (i : Rows a p q) :
    detect D a i y (assemble D a ψ) = ψ i y := by
  simp [assemble,map_sum,detect_inject D a _ _ _ hy]

theorem assemble_support (ψ : Rows a p q → RTest a.val.domain)
    {L : Set (Paired.Model a.val.dim)} (hs : ∀ i, tsupport (ψ i) ⊆ L) :
    Supported (mixed D p q (assemble D a ψ)) (carriage a L) := by
  intro c z hn
  change value z (columnAt D c (assemble D a ψ)) = 0
  rw [assemble,map_sum,map_sum]
  exact Finset.sum_eq_zero fun i _ ↦ inject_support D a i _ (hs i) c z hn

end DisplayProbe.LaplaceChart

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
