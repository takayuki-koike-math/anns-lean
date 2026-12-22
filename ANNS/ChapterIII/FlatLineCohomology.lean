module

public import ANNS.ChapterIII.FlatLineDimension
public import ANNS.ChapterII.UnderlyingComparison

/-! # ANNS III.2.197. The right derived global section functor of II.3.61, and actual line bundles of III.2.58 -/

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

abbrev group (M : Modules.Mod X.space.toRingedSpace) :=
  (Underlying.D (Modules.ring X.space.toRingedSpace) 0).obj M

abbrev action (M : Modules.Mod X.space.toRingedSpace) : Module ℂ (group M) :=
  Module.compHom _ X.scalar

attribute [local instance] scalar action

def in_degree_zero (M : Modules.Mod X.space.toRingedSpace) :
    group M ≃ₗ[ℂ] H0 M :=
  let e := ((sheafCohomology_zero X.space.toTopCat
    (Modules.ring X.space.toRingedSpace) ⊤).app M).toLinearEquiv
  { e.toAddEquiv with map_smul' := fun z x => e.map_smul (X.scalar z) x }

theorem cohomology [CompactSpace X.space] [ConnectedSpace X.space]
    (h : IsComplexSpace X) (r : Reduced X) (d : Unitary b) :
    Module.Finite ℂ (group M) ∧
      (Module.finrank ℂ (group M) = 0 ∨ Module.finrank ℂ (group M) = 1) ∧
      (Module.finrank ℂ (group M) = 1 ↔ cl b = 0) := by
  obtain ⟨f,t⟩ := sections_dimension b h r d
  refine ⟨Module.Finite.of_injective _ (in_degree_zero M).injective,?_⟩
  rw [(in_degree_zero M).finrank_eq]
  exact t

open SpaceBundle

/-- III.2.58 applied to the structure sheaf. -/
def productLine (h : IsComplexSpace X) : Object X 1 :=
  ofData h (RankDescent.Frames.ofRank (unit_invertible X.space.toRingedSpace)).transition

theorem product_iso (h : IsComplexSpace X) :
    Nonempty ((productLine h).sections ≅ structureLine X) :=
  Object.from_rank h (unit_invertible X.space.toRingedSpace)

theorem trivial_iff (h : IsComplexSpace X) (r : Reduced X) (P : Object X 1)
    (b : Framing P.sections) : cl b = 0 ↔ P.Isomorphic h (productLine h) := by
  obtain ⟨e⟩ := product_iso h
  rw [class_zero,Object.iso_sections h r]
  exact ⟨fun ⟨u⟩ => ⟨u.symm ≪≫ e.symm⟩,fun ⟨u⟩ => ⟨e.symm ≪≫ u.symm⟩⟩

/-- Locally constant unitary transitions in some holomorphic framing. -/
def Flat (P : Object X 1) : Prop :=
  ∃ b : Framing P.sections, Unitary b ∧ ∀ i j, IsLocallyConstant
    (fun p : ↥(b.family i ⊓ b.family j) =>
      X.value p (coeff (b.frame i) (b.frame j) inf_le_left inf_le_right))

theorem dimension [CompactSpace X.space] [ConnectedSpace X.space]
    (h : IsComplexSpace X) (r : Reduced X) (P : Object X 1)
    (b : Framing P.sections) (d : Unitary b) :
    Module.Finite ℂ (group P.sections) ∧
      (Module.finrank ℂ (group P.sections) = 0 ∨ Module.finrank ℂ (group P.sections) = 1) ∧
      (Module.finrank ℂ (group P.sections) = 1 ↔ P.Isomorphic h (productLine h)) := by
  rw [← trivial_iff h r P b]
  exact cohomology b h r d

theorem flat_dimension [CompactSpace X.space] [ConnectedSpace X.space]
    (h : IsComplexSpace X) (r : Reduced X) (P : Object X 1) (d : Flat P) :
    Module.Finite ℂ (group P.sections) ∧
      (Module.finrank ℂ (group P.sections) = 0 ∨ Module.finrank ℂ (group P.sections) = 1) ∧
      (Module.finrank ℂ (group P.sections) = 1 ↔ P.Isomorphic h (productLine h)) := by
  obtain ⟨t,ht,_⟩ := d
  exact dimension h r P t ht

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.FlatLine
