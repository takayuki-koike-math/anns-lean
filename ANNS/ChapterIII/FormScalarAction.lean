module

public import ANNS.ChapterIII.ConnectionExtension
public import ANNS.ChapterIII.LocalZeroColumn

/-! # ANNS III.2.19. The intrinsic wedge action and scalar differentiation. -/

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

/-- Scalar forms on the base, read in the same displays as the columns.
The transformation rule uses only the coordinate change. -/
structure BaseForm (U : Opens X) where
  val : ∀ a : P.Inside U, Local a.val.domain
  change : ∀ (a b : P.Display) (ha : a.base ≤ U) (hb : b.base ≤ U)
    (h : a.base ≤ b.base), val ⟨a,ha⟩ = pull (a.substitution b h) (val ⟨b,hb⟩)

namespace BaseForm

variable {P} (α : P.BaseForm U)

def exterior : P.BaseForm U where
  val a := d (direction a.val.domain) (α.val a)
  change a b ha hb h := by
    rw [α.change a b ha hb h]
    exact ((a.substitution b h).pullForm_d _).symm

def wedge (v : P.MixedForm U) : P.MixedForm U :=
  ⟨fun a ↦ front (α.val a) (v.val a), by
    intro a b ha hb h
    change front (α.val ⟨a,ha⟩) (v.val ⟨a,ha⟩) =
      a.transform b h (front (α.val ⟨b,hb⟩) (v.val ⟨b,hb⟩))
    rw [α.change a b ha hb h,P.mixed_change v a b ha hb h,
      a.transition_eq b h,a.transition_eq b h]
    exact front_pull _ (a.transitionMatrix b h) _ _⟩

end BaseForm

theorem section_column (v : P.Form U 0 0) (a : P.Inside U) :
    ∃! u, sectionColumn a.val.domain r u = v.val a :=
  column_section (v.property.2 a.val a.property)

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
