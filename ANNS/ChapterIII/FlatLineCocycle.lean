module

public import ANNS.ChapterIII.FlatLineCohomology

/-! # ANNS III.2.197. Testing the original 1 × 1 matrices, and transport along equality in Pic -/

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

variable (P : Object X 1)

def unitMatrices : Prop :=
  ∀ i j (x : ↥(P.A.U i ⊓ P.A.U j)), ‖X.value x ((P.A.matrix i j).val 0 0)‖ = 1

theorem transition (i j : P.A.I) :
    coeff (P.A.frames.line.frame i) (P.A.frames.line.frame j) inf_le_left inf_le_right =
      (P.A.matrix i j).val 0 0 := by
  have e := (P.A.basis i).line_change (P.A.basis j)
    (inf_le_left : P.A.U i ⊓ P.A.U j ≤ P.A.U i) inf_le_right
  rw [P.A.change_g] at e
  have a : P.A.g i j inf_le_left inf_le_right = P.A.matrix i j := resGL_id _
  rw [a] at e
  exact e

theorem unitary_iff : Unitary P.A.frames.line ↔ unitMatrices P := by
  constructor
  · intro d i j x
    rw [← transition P i j]
    exact d i j x
  intro d i j x
  rw [transition]
  exact d i j x

variable [CompactSpace X.space] [ConnectedSpace X.space]

theorem matrix_dimension (h : IsComplexSpace X) (r : Reduced X) (d : unitMatrices P) :
    Module.Finite ℂ (group P.sections) ∧
      (Module.finrank ℂ (group P.sections) = 0 ∨ Module.finrank ℂ (group P.sections) = 1) ∧
      (Module.finrank ℂ (group P.sections) = 1 ↔ P.Isomorphic h (productLine h)) :=
  dimension h r P P.A.frames.line ((unitary_iff P).mpr d)

theorem representative {N : Modules.Mod X.space.toRingedSpace}
    (h : IsComplexSpace X) (r : Reduced X) (n : Modules.Invertible N)
    (d : Unitary b) (e : lineClass N n = cl b) :
    Module.Finite ℂ (group N) ∧
      (Module.finrank ℂ (group N) = 0 ∨ Module.finrank ℂ (group N) = 1) ∧
      (Module.finrank ℂ (group N) = 1 ↔ lineClass N n = 0) := by
  obtain ⟨a⟩ := (class_eq_iff n (Framing.frames_iff.mp ⟨b⟩)).mp e
  let u := ((Underlying.D (Modules.ring X.space.toRingedSpace) 0).mapIso a).toLinearEquiv
  let t : group N ≃ₗ[ℂ] group M :=
    { u.toAddEquiv with map_smul' := fun z x => u.map_smul (X.scalar z) x }
  have ⟨f,k⟩ := cohomology b h r d
  refine ⟨Module.Finite.of_injective _ t.injective,?_⟩
  rw [t.finrank_eq,e]
  exact k

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.FlatLine
