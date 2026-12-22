module

public import ANNS.ChapterIII.DolbeaultCutTransport
public import ANNS.ChapterIII.DolbeaultLocalRecovery

/-! # ANNS III.2.120. The cutoff of a form recovered simultaneously in all displays -/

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
open AnalyticGeometry.Integration.Restriction
open scoped ComplexConjugate
variable {y : Paired.Model a.val.dim}

variable (c : Cut a)

def cutAction (u : D.Global p q) := assemble D a (input D a (cutTest a c) u)

theorem cut_here (u : D.Global p q) (hx : x ∈ a.val.base) (i : Fin r) :
    Form.point (D.readForm p q (cutAction D a c u)) a.val x i =
      (c.val x : ℂ) • Form.point (D.readForm p q u) a.val x i := by
  let y := chartMap a x
  have hy := of_base a hx
  have he (v : D.Global p q) :
      Form.point (D.readForm p q v) a.val x i =
        field a (fun l ↦ detect D a l y v) i := by
    rw [field_read D a v hy,column_point D a _ hx,chartMap,ContinuousLinearEquiv.apply_symm_apply]
  rw [he,he]
  have hE (j : Rows a p q) :
      detect D a j y (cutAction D a c u) = (c.val x : ℂ) * detect D a j y u := by
    rw [cutAction,detect_assemble D a _ hy]
    change cutTest a c (chartMap a x) * detect D a j y u = _
    rw [cutTest_apply a c hx]
  simp only [field,hE,Finset.sum_apply,Pi.smul_apply,Finset.smul_sum,smul_smul]

theorem cut_everywhere (u : D.Global p q) (d : P.Display) (hx : x ∈ d.base) (i : Fin r) :
    Form.point (D.readForm p q (cutAction D a c u)) d x i =
      (c.val x : ℂ) • Form.point (D.readForm p q u) d x i := by
  by_cases hy : x ∈ a.val.base
  · rw [Form.point_change _ d a.val hx hy trivial,Form.point_change _ d a.val hx hy trivial,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [cut_here D a c u hy,map_smul,smul_comm]
  have hK := (cutTest a c).tsupport_subset
  have hn : x ∉ carriage a (tsupport (cutTest a c)) :=
    fun h' ↦ hy (carriage_sub a hK h')
  have hv := assemble_support D a _ (input_support D a (cutTest a c) u)
  rw [cutAction,outside D ⟨d,le_top⟩ _ hv hx hn,
    image_eq_zero_of_notMem_tsupport (show x ∉ tsupport c.val from fun h' ↦ hy (c.within_base h')),
    Complex.ofReal_zero,zero_smul]

end DisplayProbe.LaplaceChart

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
