module

public import ANNS.ChapterIII.CompatibleConnection
public import ANNS.ChapterIII.HolomorphicPart

/-! # ANNS III.2.20. Prescribing the operator (145), without choosing a frame. -/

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

/-- Subtracting the given Dolbeault operator from D leaves a (1,0)-form
for every smooth section on every open subset. -/
def HasDbar : Prop :=
  ∀ (U : Opens X) (v : P.Form U 0 0), ∃ w : P.Form U 1 0,
    (B.connection U v).val = P.asMixed U 1 0 w +
      P.asMixed U 0 1 (P.dbar U 0 0 v)

theorem local_sub (v : P.Form U 0 0) (a : P.Inside U) :
    ((B.connection U v).val - P.asMixed U 0 1 (P.dbar U 0 0 v)).val a =
      holOp (B.localOp a.val).matrix (v.val a) :=
  subtract_anti _ _

theorem hasDbar_iff : B.HasDbar ↔ ∀ a, Typed 1 0 (B.localOp a).matrix := by
  constructor
  · intro e a
    apply (prescribed_iff _).mp
    intro v
    obtain ⟨w,hw⟩ := e a.base (a.localSection v)
    have h := B.local_sub (a.localSection v) ⟨a,le_rfl⟩
    rw [hw,add_sub_cancel_right,a.localSection_apply] at h
    rw [subtract_anti,← h]
    exact w.property.2 a le_rfl
  · intro e U v
    let u := (B.connection U v).val - P.asMixed U 0 1 (P.dbar U 0 0 v)
    have ht : P.ofDegree 1 0 u.val := by
      intro a ha
      change TypedColumn 1 0 (u.val ⟨a,ha⟩)
      rw [show u.val ⟨a,ha⟩ = _ from B.local_sub v ⟨a,ha⟩]
      exact holOp_degree (e a) (p := 0) (q := 0) (v.property.2 a ha)
    exact ⟨⟨u.val,u.property,ht⟩,(sub_add_cancel _ _).symm⟩

end Connection

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
