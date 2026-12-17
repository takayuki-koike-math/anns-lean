module

public import ANNS.ChapterIII.ConnectionAntiPart

/-! # ANNS III.2.20. The unique Chern connection on any holomorphic vector bundle. -/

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

namespace Metric

variable {P} (h : P.Metric)

def connection : P.Connection where
  localOp a := Operator.ofMatrix (h.Γ a) (h.gamma_type a).one
  agrees a b e := by
    apply agrees_iff.mpr
    rw [Operator.matrix_ofMatrix,Operator.matrix_ofMatrix]
    exact h.gauge a b e

theorem matrix_eq (a : P.Display) : (h.connection.localOp a).matrix = h.Γ a :=
  Operator.matrix_ofMatrix _ (h.gamma_type a).one

theorem compatible : h.Compatible h.connection := by
  apply h.compatible_iff.mpr
  intro a
  rw [h.matrix_eq]
  exact chern_compatible (h.unit a) (h.hermitian a)

theorem hasDbar : h.connection.HasDbar := by
  apply h.connection.hasDbar_iff.mpr
  intro a
  rw [h.matrix_eq]
  exact h.gamma_type a

theorem unique {B : P.Connection} (hc : h.Compatible B) (he : B.HasDbar) :
    B = h.connection := by
  apply Connection.ext
  intro a
  rw [h.matrix_eq]
  exact chern_unique (h.unit a) (h.hermitian a) (B.hasDbar_iff.mp he a)
    (h.compatible_iff.mp hc a)

/-- Proposition III.2.20, with the anti-holomorphic part specified by
the already defined operator on smooth sections (145). -/
theorem proposition_2_20 : ∃! B : P.Connection, h.Compatible B ∧ B.HasDbar :=
  ⟨h.connection,⟨h.compatible,h.hasDbar⟩,fun _ hB ↦ h.unique hB.1 hB.2⟩

theorem on_sections : ∃! L : P.SectionConnection,
    h.Compatible (P.definition_2_19 L) ∧ (P.definition_2_19 L).HasDbar := by
  refine ⟨P.definition_2_19.symm h.connection,by
    simp only [Equiv.apply_symm_apply]; exact ⟨h.compatible,h.hasDbar⟩,fun L he ↦ ?_⟩
  apply P.definition_2_19.injective
  rw [Equiv.apply_symm_apply]
  exact h.unique he.1 he.2

end Metric

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
