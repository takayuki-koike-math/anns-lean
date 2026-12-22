module

public import ANNS.ChapterIII.CurvatureUnitSpectrum

/-! # ANNS III.2.119. The Nakano operator for the curvature metric is q times the identity in bidegree (n,q) -/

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

theorem line_self {G : OneOne.Mat n} (hg : G.PosDef) {v : Alg n} (hv : ofType n q v) :
    lineOperator G G v = (q : ℂ) • v := by
  let d := increasingFrame hg hg.isHermitian
  have he : d.γ = fun _ ↦ 1 :=
    (increasing_values hg hg.isHermitian).trans (funext (eigen_self hg hg.isHermitian rfl))
  apply back_injective d.invertible
  rw [d.normalized,map_smul,he]
  refine type_induction
    (fun w ↦ lineOperator 1 (FiberHodge.diag (fun _ : Fin n ↦ 1)) w = (q : ℂ) • w)
    ?_ (by simp) ?_ ?_ (back_type d.B hv)
  · intro J K
    rw [diagonal_eigenvector,chargeOf_top]
    simp [selected]
  · intro a c ha hc
    rw [map_add,ha,hc,smul_add]
  · intro z a ha
    rw [map_smul,ha,smul_comm]

theorem nakano_curvature (hp : h.IsPositive) (b : A.Pure n)
    {u : P.MixedForm ⊤} (hv : P.ofDegree n q u.val) (x : X) :
    centralValue (nakano (curvatureMetric h hp b) h ⊤ u) b x =
      (q : ℂ) • centralValue u b x := by
  rw [central_nakano]
  exact line_self (centralCurvature_pos h hp b x) (degree_center hv b x 0)

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
