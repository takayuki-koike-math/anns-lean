module

public import ANNS.ChapterIII.MixedFormSpace
public import ANNS.ChapterIII.FrameMatrixForms

/-! # ANNS III.2.19. Connections on local sections and descent of the extended operators. -/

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

/-- Operators on *all* local sections satisfying the ordinary Leibniz
rule. Only agreement on sections is required. The transformation law on
forms and the tensorial transformation of curvature are consequences. -/
structure Connection where
  localOp : ∀ a : P.Display, Operator a.domain r
  agrees : ∀ (a b : P.Display) (h : a.base ≤ b.base),
    Agrees (a.substitution b h) (a.transitionMatrix b h) (localOp a) (localOp b)

namespace Connection

variable {P} (B : P.Connection)

theorem ext {B C : P.Connection}
    (he : ∀ a, (B.localOp a).matrix = (C.localOp a).matrix) : B = C := by
  have h : B.localOp = C.localOp := funext fun a ↦ Operator.ext (he a)
  cases B; cases C; cases h; rfl

theorem gauge (a b : P.Display) (h : a.base ≤ b.base) :
    Gauge (a.substitution b h) (a.transitionForm b h)
      (B.localOp a).matrix (B.localOp b).matrix :=
  agrees_iff.mp (B.agrees a b h)

theorem change (a b : P.Display) (h : a.base ≤ b.base) (u : Column b.domain r) :
    (B.localOp a).extend (a.transform b h u) =
      a.transform b h ((B.localOp b).extend u) := by
  rw [a.transition_eq b h,a.transition_eq b h]
  exact (B.gauge a b h).operate (a.transition_degree b h) u

theorem gauge_curvature (a b : P.Display) (h : a.base ≤ b.base) :
    curvature (B.localOp a).matrix * a.transitionForm b h =
      a.transitionForm b h * pullM (a.substitution b h) r (curvature (B.localOp b).matrix) :=
  (B.gauge a b h).curvature (a.transition_degree b h)
    (B.localOp a).one_matrix (B.localOp b).one_matrix

end Connection

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
