module

public import ANNS.ChapterIII.ConnectionOnSections

/-! # ANNS III.2.19. Equivalence with the intrinsic Leibniz rule on sections. -/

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

theorem localSection_op (a : P.Display) (s : Sections a.domain r) :
    (B.connection a.base (a.localSection s)).val.val ⟨a,le_rfl⟩ = (B.localOp a).D s :=
  B.on_sections _ ⟨a,le_rfl⟩ _ (a.localSection_apply s)

theorem from_sections : B.onSections.connection = B := by
  apply ext
  intro a
  exact Matrix.ext fun i j ↦ congrFun (B.localSection_op a (Pi.single j 1)) i

end Connection

namespace SectionConnection

variable {P} (L : P.SectionConnection)

theorem same_op (a : P.Display) (v : P.Form a.base 0 0) :
    (L.connection.onSections.op a.base v).val.val ⟨a,le_rfl⟩ =
      (L.op a.base v).val.val ⟨a,le_rfl⟩ := by
  obtain ⟨s,rfl⟩ := a.local_full v
  exact L.connection.localSection_op a s

theorem recover : L.connection.onSections = L := by
  apply ext
  intro U v
  apply Subtype.ext
  apply Subtype.ext
  funext a
  change (P.restrictMixed a.property (L.connection.onSections.op U v).val).val ⟨a.val,le_rfl⟩ =
    (P.restrictMixed a.property (L.op U v).val).val ⟨a.val,le_rfl⟩
  rw [L.connection.onSections.natural,L.natural]
  exact L.same_op _ _

end SectionConnection

/-- Local agreement on scalar-valued columns is equivalent to an intrinsic
Leibniz operator on all smooth sections, natural for restriction. -/
def definition_2_19 : P.SectionConnection ≃ P.Connection where
  toFun := SectionConnection.connection
  invFun := Connection.onSections
  left_inv := SectionConnection.recover
  right_inv := Connection.from_sections

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
