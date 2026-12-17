module

public import ANNS.ChapterIII.InvertibleField

/-! # ANNS III.2.19. The explicit inverse, differential term, and tensorial transformation. -/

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

namespace Display

variable {P} (a b : P.Display)

theorem transition_mul (h : a.base ≤ b.base) (z : a.domain) (v : H r) :
    (evalM z r (a.transitionMatrix b h)) *ᵥ v =
      a.frame.read (a.e.symm z) (b.frame.write (a.e.symm z) v) := by
  funext i
  have hx := h (a.from_domain z.property)
  rw [a.coefficient_formula b hx,b.frame.read_write (b.valid hx)]
  simp only [Matrix.mulVec,dotProduct,evalM_apply]
  exact Finset.sum_congr rfl fun j _ ↦ congrArg (· * v j) (a.transition_value b h i j z.property)

theorem transition_unit (h : a.base ≤ b.base) :
    IsUnit (a.transitionMatrix b h) := by
  apply (unit_matrix _).mpr
  intro z
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro u v e
  rw [a.transition_mul b h z,a.transition_mul b h z] at e
  have ha := a.from_domain z.property
  have hb := h ha
  exact (Function.LeftInverse.injective (b.frame.read_write (b.valid hb)))
    ((Function.LeftInverse.injective (a.frame.write_read (a.valid ha))) e)

def inverseTransition (h : a.base ≤ b.base) : Square a.domain r :=
  includeM _ r (a.transitionMatrix b h)⁻¹

theorem left_transition (h : a.base ≤ b.base) :
    a.inverseTransition b h * a.transitionForm b h = 1 :=
  include_left (a.transition_unit b h)

theorem right_transition (h : a.base ≤ b.base) :
    a.transitionForm b h * a.inverseTransition b h = 1 :=
  include_right (a.transition_unit b h)

end Display

namespace Connection

variable {P} (B : P.Connection)

theorem change_matrix (a b : P.Display) (h : a.base ≤ b.base) :
    pullM (a.substitution b h) r (B.localOp b).matrix =
      a.inverseTransition b h * (B.localOp a).matrix * a.transitionForm b h +
        a.inverseTransition b h * diff (a.transitionForm b h) :=
  (B.gauge a b h).explicit (a.left_transition b h)

theorem change_curvature (a b : P.Display) (h : a.base ≤ b.base) :
    pullM (a.substitution b h) r (curvature (B.localOp b).matrix) =
      a.inverseTransition b h * curvature (B.localOp a).matrix * a.transitionForm b h := by
  rw [Matrix.mul_assoc,B.gauge_curvature,← Matrix.mul_assoc,a.left_transition,one_mul]

end Connection

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
