module

public import ANNS.ChapterIII.UnitaryPresentation
public import ANNS.ChapterII.RankDescentTransport

/-! # ANNS III.2.123. Recovery of compatible unitary flat frames in the correspondence of III.2.58 -/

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

open AnalyticGeometry AnalyticGeometry.SpaceBundle
open scoped ComplexOrder ComplexConjugate Matrix
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
set_option maxHeartbeats 2080000

open RankDescent
open InternalHom (space)
variable {M : Modules.Mod (space A.functions)} (e : Frames M r)

theorem recovered_change (i j : e.I) (y : ↥(e.U i ⊓ e.U j)) :
    ((Gluing.ofFrames (A := A) e).data.transition i j y.val).val =
      Flat.value (X := A.object) (e.transition.matrix i j) y := by
  have eq : ((Gluing.ofFrames (A := A) e).data.transition i j y.val).val =
      (evaluateOn A.functions (e.transition.matrix i j) y.val).val := by
    apply Matrix.ext_of_mulVec_single
    intro l
    let v : H r := Pi.single l 1
    have he := (Gluing.ofFrames (A := A) e).data.toAtlas.transition_formula i j y.val
      y.property.1 y.property.2 v
    exact congrArg Prod.snd (he.symm.trans
      (Gluing.transition (A := A) e.transition i j y.val y.property.1 y.property.2 v))
  rw [eq,evaluateOn_mem _ y.property]
  apply Matrix.ext
  intro k l
  exact (Atlas.value (A := A) (W := e.U i ⊓ e.U j) _ y).symm

theorem recovered_flat (h : Flat.Compatible A.object e) :
    (Gluing.ofFrames (A := A) e).data.IsUnitaryFlat := by
  intro i j
  change IsLocallyConstant (fun y : ↥(e.U i ⊓ e.U j) ↦ _) ∧ _
  simp only [recovered_change (A := A) e]
  exact ⟨Flat.locally_constant (h i j), Flat.value_unitary (h i j)⟩

theorem compatible_transport (E : Object A r) (f : M ≅ E.sheaf)
    (u : Flat.Compatible A.object E.data.frames) :
    Flat.Compatible A.object (E.data.frames.transport f) := by
  intro i j
  have he : (E.data.frames.transport f).transition.matrix i j =
      E.data.frames.transition.matrix i j :=
    Triv.transport_change _ _ f inf_le_left inf_le_right
  rw [he]
  exact u i j

theorem flat_bundle_iff [T2Space X] [SecondCountableTopology X] :
    Flat.definition_2_123 A.object M r ↔
      0 < r ∧ ∃ E : Object A r, Nonempty (M ≅ E.sheaf) ∧ E.data.IsUnitaryFlat := by
  constructor
  · rintro ⟨h⟩
    exact ⟨h.positive,Gluing.ofFrames h.frames,⟨Gluing.recover h.frames⟩,
      recovered_flat h.frames h.compatible⟩
  · rintro ⟨hr,E,⟨f⟩,u⟩
    exact ⟨hr,E.data.frames.transport f,compatible_transport E f (E.data.unitary_iff.mp u)⟩

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
