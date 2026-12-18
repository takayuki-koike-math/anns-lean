module

public import ANNS.ChapterIII.SubspaceMap
public import ANNS.ChapterIII.ComplexLocalCompact
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-! # ANNS III.2.33. Holomorphic maps and the full subcategory of complex spaces (III.2.35) -/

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

abbrev complexSpaces : ObjectProperty LocRingSpC := IsComplexSpace
abbrev CpxSp := complexSpaces.FullSubcategory

namespace CpxSp

abbrev inclusion : CpxSp ⥤ LocRingSpC := complexSpaces.ι
abbrev ofSpace (R : LocRingSpC) (h : IsComplexSpace R) : CpxSp := ⟨R,h⟩

abbrev HolomorphicMap (X Y : CpxSp) := X.obj ⟶ Y.obj
abbrev Biholomorphism (X Y : CpxSp) := X.obj ≅ Y.obj
def Biholomorphic (X Y : CpxSp) := Nonempty (Biholomorphism X Y)

def definition_2_33 (X Y : CpxSp) : (X ⟶ Y) ≃ HolomorphicMap X Y :=
  complexSpaces.fullyFaithfulι.homEquiv

def definition_2_35 : inclusion.FullyFaithful := complexSpaces.fullyFaithfulι

variable {X Y : CpxSp}

theorem biholomorphic_iff : Biholomorphic X Y ↔ Nonempty (X ≅ Y) :=
  ⟨fun ⟨e⟩ ↦ ⟨complexSpaces.isoMk e⟩,fun ⟨e⟩ ↦ ⟨inclusion.mapIso e⟩⟩

theorem holomorphic_data (f : X ⟶ Y) :
    Continuous f.hom.val.base ∧
    (∀ (U : Opens Y.obj.space) (a : ℂ),
      f.hom.val.c.app (op U) (constants Y.obj.space Y.obj.scalar U a) =
        constants X.obj.space X.obj.scalar ((Opens.map f.hom.val.base).obj U) a) ∧
    ∀ p, IsLocalHom (f.hom.val.stalkMap p).hom :=
  ⟨f.hom.val.base.hom.continuous,(LocRingSpC.compatible_iff _).mp f.hom.property,f.hom.val.prop⟩

theorem residue_id (f : X ⟶ Y) (p : X.obj.space) (s : Y.obj.space.residueField (f.hom.val.base p)) :
    (X.obj.residueEquiv p).symm (LocallyRingedSpace.residueFieldMap f.hom.val p s) =
      (Y.obj.residueEquiv (f.hom.val.base p)).symm s :=
  LocRingSpC.residue_identity f.hom p s

end CpxSp

end ANNS.ChapterIII.ComplexGeometry
