module

public import ANNS.ChapterIII.SmoothFunctionAction
public import ANNS.ChapterIII.TotalExterior

/-! # ANNS III.2.19. Definition III.2.19, its graded extension, and tensoriality of curvature. -/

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

open Bidegree.WithFrame.Connection

namespace Connection

variable {P} (B : P.Connection)

theorem leibniz {f : X → ℂ} (hf : P.SmoothOn U f) (s : P.Form U 0 0) :
    (B.connection U (hf.mul s)).val =
      hf.form.exterior.wedge (P.asMixed U 0 0 s) + hf.form.wedge (B.connection U s).val :=
  Subtype.ext (funext fun a ↦ connection_leibniz (B.localOp a.val).one_matrix
    (hf.read a) (s.val a))

theorem graded_leibniz (α : P.BaseForm U) (hα : ∀ a, α.val a ∈ totalDegree a.val.domain k)
    (v : P.MixedForm U) :
    B.D U (α.wedge v) = α.exterior.wedge v + ((-1:ℂ)^k) • α.wedge (B.D U v) :=
  Subtype.ext (funext fun a ↦ total_graded (B.localOp a.val).one_matrix (hα a) (v.val a))

theorem degree_shift (v : P.MixedForm U)
    (hv : ∀ a i, v.val a i ∈ totalDegree a.val.domain k) (a : P.Inside U)
    (i : Fin r) : (B.D U v).val a i ∈ totalDegree a.val.domain (k+1) :=
  total_operate (B.localOp a.val).one_matrix (hv a) i

theorem curvature_degree (a : P.Display) (i j : Fin r) :
    curvature (B.localOp a).matrix i j ∈ totalDegree a.domain 2 :=
  total_curvature (B.localOp a).one_matrix i j

theorem square_linear {f : X → ℂ} (hf : P.SmoothOn U f) (v : P.MixedForm U) :
    B.D U (B.D U (hf.form.wedge v)) = hf.form.wedge (B.D U (B.D U v)) := by
  apply Subtype.ext
  funext a
  rw [B.formula_146]
  change _ = front (scalar _ (hf.read a)) ((B.D U (B.D U v)).val a)
  rw [B.formula_146]
  exact curvature_linear _ (hf.read a) (v.val a)

end Connection

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
