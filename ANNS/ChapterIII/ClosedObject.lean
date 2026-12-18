module

public import ANNS.ChapterIII.ClosedLocalRing

/-! # ANNS III.2.28. The closed subspace and its inclusion in the complex locally ringed category -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace DefiningIdeal

variable (J : DefiningIdeal R)

def scalar : ℂ →+* Sections J.space ⊤ := (J.restriction ⊤).comp R.scalar

theorem residue_surj (p : J.space) :
    Function.Surjective ((J.space.Γevaluation p).hom.comp J.scalar) := by
  intro c
  let : IsLocalRing (J.space.presheaf.stalk p) := J.local_stalk p
  obtain ⟨z,rfl⟩ := IsLocalRing.residue_surjective (R := J.space.presheaf.stalk p) c
  obtain ⟨y,rfl⟩ := J.germRestrict_surjective p z
  obtain ⟨a,ha⟩ := R.residue_surj (J.j p) (R.space.residue (J.j p) y)
  refine ⟨a,?_⟩
  exact (LocallyRingedSpace.Γevaluation_naturality_apply J.inclusionLRS p
    (R.scalar a)).symm.trans (congrArg (LocallyRingedSpace.residueFieldMap J.inclusionLRS p) ha)

abbrev object : LocRingSpC := ⟨J.space,J.scalar,J.residue_surj⟩

def inclusionMap : J.object ⟶ R := ⟨J.inclusionLRS,fun _ ↦ rfl⟩

theorem inclusion_base (p : J.base) : J.inclusionMap.val.base p = p.val := rfl

theorem inclusion_app (U : Opens R.space) (s : Sections R.space U) :
    J.inclusionMap.val.c.app (op U) s = J.restriction U s := rfl

theorem inclusion_stalk (p : J.base) (z : LocalRing R p.val) :
    J.inclusionMap.val.stalkMap p z = J.germRestrict p z := rfl

theorem value_restrict (p : J.pre U) (s : Sections R.space U) :
    J.object.value (U := J.pre U) p (J.restriction U s) =
      R.value (U := U) ⟨p.val.val,p.property⟩ s :=
  LocRingSpC.remark_3_95 J.inclusionMap p s

def residueField (p : J.base) : J.object.space.residueField p ≃+* ℂ :=
  (J.object.residueEquiv p).symm

end DefiningIdeal

end ANNS.ChapterIII.ComplexGeometry
