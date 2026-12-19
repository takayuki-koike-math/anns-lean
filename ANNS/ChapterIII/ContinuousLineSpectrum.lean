module

public import ANNS.ChapterIII.GlobalLineSpectrum
public import ANNS.ChapterIII.TangentCurvature

/-! # ANNS III.2.109. Continuity of the ordered curvature eigenvalues without choosing a continuous eigenbasis -/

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
    [TopologicalSpace (TotalSpace (H 1) V)]

namespace Presentation

variable (P : Presentation A V 1)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

open MeasureTheory HodgeVolume
open scoped InnerProductSpace

variable (h : P.Metric)
set_option backward.defeqAttrib.useBackward true

open scoped MatrixOrder Matrix.Norms.L2Operator

theorem continuous_displayEigen (a : P.Display) (i : Fin a.dim) :
    Continuous (fun z : a.domain ↦ displayEigen g h a z i) := by
  apply continuous_eigen (g := fun z : a.domain ↦ (a.baseMetric g).m z)
    (f := fun z : a.domain ↦ curvatureMatrix h a z)
  · refine continuous_matrix fun j k ↦ continuous_iff_continuousAt.mpr fun z ↦ ?_
    exact (((a.baseMetric g).smooth _ z.property j k).continuousAt.comp
      continuous_subtypeVal.continuousAt)
  · refine continuous_matrix fun j k ↦ continuous_iff_continuousAt.mpr fun z ↦ ?_
    exact ((curvature_smooth h a _ z.property j k).continuousAt.comp
      continuous_subtypeVal.continuousAt)

theorem continuous_eigenvalue (i : Fin n) :
    Continuous (fun x ↦ eigenvalue g h x i) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  let a := (Metric.center P b x).val
  have hx : x ∈ a.base := Metric.center_mem P b x
  have hloc : ContinuousOn (fun z ↦ localEigen g h a z i) a.domain := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact (continuous_displayEigen g h a i).congr (fun z ↦ (localEigen_fin g h a z i).symm)
  refine ((hloc.continuousAt (a.domain.isOpen.mem_nhds (a.to_domain hx))).comp
    (a.e.continuousAt (a.source hx))).congr ?_
  filter_upwards [a.base.isOpen.mem_nhds hx] with y hy
  exact (eigenvalue_local g h a hy i).symm

theorem eigenvalue_center (x : X) (i : Fin n) :
    let a := (Metric.center P b x).val
    eigenvalue g h x i = displayEigen g h a
      ⟨a.e x,a.to_domain (Metric.center_mem P b x)⟩ i := by
  rw [eigenvalue_local g h _ (Metric.center_mem P b x)]
  exact localEigen_fin g h (Metric.center P b x).val ⟨_,Display.to_domain _ (Metric.center_mem P b x)⟩ i

theorem monotone_eigenvalue (x : X) : Monotone (eigenvalue g h x) := by
  intro i j hij
  rw [eigenvalue_center,eigenvalue_center]
  exact displayEigen_mono g h _ _ hij

theorem positive_eigenvalue (hp : ∀ a, h.PositiveCurvature a)
    (x : X) (i : Fin n) : 0 < eigenvalue g h x i := by
  rw [eigenvalue_center]
  exact displayEigen_positive g h (Metric.center P b x).val (hp _) _ i

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
