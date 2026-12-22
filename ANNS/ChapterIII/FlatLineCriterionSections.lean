module

public import ANNS.ChapterIII.FlatLineCocycle
public import ANNS.ChapterIII.UnitaryLineClasses

/-! # ANNS III.2.197. Direct application of the structure of III.2.123 to the dimension theorem for H⁰ -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.FlatLine

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set
open scoped Topology
open Descent Descent.Frame Potentials Plurisubharmonic Plurisubharmonic.Space Plurisubharmonic.Poles
variable {X : LocRingSpC} {U V W : Opens X.space} {M : Modules.Mod X.space.toRingedSpace}
variable (b : Framing M)

open SpaceBundle RankDescent
attribute [local instance] action

variable (u : SpaceBundle.Flat.Structure X M 1)

theorem line_coefficient (i j : u.frames.I) :
    coeff (u.frames.line.frame i) (u.frames.line.frame j) inf_le_left inf_le_right =
      (u.frames.transition.matrix i j).val 0 0 := by
  have e := (u.frames.e i).line_change (u.frames.e j)
    (inf_le_left : u.frames.U i ⊓ u.frames.U j ≤ u.frames.U i) inf_le_right
  rw [← u.frames.transition_g] at e
  have k : u.frames.transition.g i j inf_le_left inf_le_right =
      u.frames.transition.matrix i j := resGL_id _
  rw [k] at e
  exact e

theorem unitary_of_structure : Unitary u.frames.line := by
  intro i j p
  rw [line_coefficient u]
  exact Hypersurface.unitary_one ⟨_,SpaceBundle.Flat.value_unitary (u.compatible i j) p⟩

theorem locally_constant_of_structure (i j : u.frames.I) :
    IsLocallyConstant (fun p : ↥(u.frames.U i ⊓ u.frames.U j) =>
      X.value p (coeff (u.frames.line.frame i) (u.frames.line.frame j)
        inf_le_left inf_le_right)) := by
  rw [line_coefficient u]
  exact (SpaceBundle.Flat.locally_constant (u.compatible i j)).comp (fun m => m 0 0)

theorem of_definition (P : Object X 1) (d : SpaceBundle.Flat.definition_2_123 X P.sections 1) :
    Flat P := by
  obtain ⟨u⟩ := d
  exact ⟨u.frames.line,unitary_of_structure u,locally_constant_of_structure u⟩

variable [CompactSpace X.space] [ConnectedSpace X.space]

theorem lemma_2_197 (h : IsComplexSpace X) (r : Reduced X)
    (P : Object X 1) (d : SpaceBundle.Flat.definition_2_123 X P.sections 1) :
    Module.Finite ℂ (group P.sections) ∧
      (Module.finrank ℂ (group P.sections) = 0 ∨ Module.finrank ℂ (group P.sections) = 1) ∧
      (Module.finrank ℂ (group P.sections) = 1 ↔ P.Isomorphic h (productLine h)) :=
  flat_dimension h r P (of_definition P d)

theorem via_class (h : IsComplexSpace X) (r : Reduced X) (n : Modules.Invertible M)
    (d : SpaceBundle.Flat.definition_2_123 X M 1) :
    Module.Finite ℂ (group M) ∧
      (Module.finrank ℂ (group M) = 0 ∨ Module.finrank ℂ (group M) = 1) ∧
      (Module.finrank ℂ (group M) = 1 ↔ lineClass M n = 0) := by
  obtain ⟨u⟩ := d
  exact cohomology u.frames.line h r (unitary_of_structure u)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.FlatLine
