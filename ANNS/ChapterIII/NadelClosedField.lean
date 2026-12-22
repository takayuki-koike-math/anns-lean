module

public import ANNS.ChapterIII.L2GraphCurrent
public import ANNS.ChapterIII.SingularHormanderTheorem
public import ANNS.ChapterIII.CurrentHorizontalKernel

/-! # ANNS III.2.134. A weakly closed L² field of bidegree (p,0) has holomorphic coefficients -/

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

open LocalDolbeault WithLp DisplayProbe.ChernPart


theorem Represents.analytic_coeff {u : L2Forms g h p 0} {f : ∀ x,Fibre g h p 0 x}
    (hu : Represents g h u f) (hc : g.Complete) (hw : WeaklyClosed g h f)
    (a : P.Inside ⊤) (i : Slot a.val.dim r p 0) :
    ∃ F : H a.val.dim → ℂ, AnalyticOnNhd ℂ F a.val.domain ∧
      F =ᵐ[volume.restrict (a.val.domain : Set _)] fieldCoeff g h a f i := by
  have hh := distribution_graph g h hc (graph_zero.mpr ((weaklyClosed_iff g h hu).mp hw))
  rw [map_zero] at hh
  have hz : onCurrents a.val.domain .anti (l2Column g h a u i.1) = 0 :=
    congrArg (fun v ↦ v.val a i.1) hh
  have hd := closed_read (l2Column_type g h a u i.1) hz i.2.1 i.2.2
  rw [l2Column,Bidegree.read_write,coordinateDistr_apply g h a i hu] at hd
  obtain ⟨F,⟨hf,he⟩,_⟩ := hd.holomorphic
  have hr : MeasureCoefficients.Represents a.val.domain volume (coeffDistribution g h a f i)
      (fieldCoeff g h a f i) := ⟨hu.coefficient_L1 g h a i,hu.coeffDistribution_apply g h a i⟩
  rw [he] at hr
  exact ⟨F.val,hf,(MeasureCoefficients.Represents.unique
    ⟨coefficient_integrable F,smoothDistr_apply F⟩ hr)⟩

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry