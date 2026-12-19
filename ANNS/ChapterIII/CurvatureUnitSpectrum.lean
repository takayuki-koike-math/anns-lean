module

public import ANNS.ChapterIII.CurvatureKahlerMetric
public import ANNS.ChapterIII.SharpLineLower

/-! # ANNS III.2.119. All eigenvalues equal one and the sum of the first q is q -/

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

set_option maxRecDepth 4096
set_option maxHeartbeats 1900000
open Fundamental

theorem eigen_self {G R : OneOne.Mat n} (hg : G.PosDef) (hr : R.IsHermitian)
    (he : G = R) (i : Fin n) : eigen hg hr i = 1 := by
  subst R
  let d := increasingFrame hg hr
  have hu : diag d.γ = 1 := d.spectrum.symm.trans d.unit
  rw [← increasing_values]
  have hi := congrArg (fun M : OneOne.Mat n ↦ M i i) hu
  simpa only [FiberHodge.diag,Matrix.diagonal_apply_eq,Matrix.one_apply_eq,Complex.ofReal_eq_one] using hi

variable (hp : h.IsPositive) (b : A.Pure n)

theorem eigenvalue_curvature (x : X) (i : Fin n) :
    eigenvalue (curvatureMetric h hp b) h x i = 1 := by
  let a := (Metric.center P b x).val
  rw [eigenvalue_local _ _ a (Metric.center_mem P b x) i]
  change localEigen _ h a (atCenter P b x) (i : Fin a.dim) = 1
  rw [localEigen_fin _ _ a (atCenter P b x) (i : Fin a.dim)]
  exact eigen_self _ _ (center_base (curvatureMetric h hp b) P x) _

theorem gamma_curvature (e : q ≤ n) :
    gammaSum (curvatureMetric h hp b) h e = fun _ ↦ (q : ℝ) := by
  funext x
  simp [gammaSum,firstSum,eigenvalue_curvature]

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
