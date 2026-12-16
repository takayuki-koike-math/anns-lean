module

public import Mathlib.Geometry.RingedSpace.LocallyRingedSpace.ResidueField
public import Mathlib.Topology.Sheaves.Functors
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import Mathlib.Analysis.Complex.Basic

/-! # II.3.89–93. Structure sheaves, stalks, local morphisms and the two sharps

The ambient categories are mathlib's categories of ringed and locally ringed
spaces (Stacks Project, Tag 01HA). The maximal ideal test uses Tag 07BJ.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

namespace ANNS.ChapterII.Ringed

universe u

/-- II.3.89 and II.3.90. The structure sheaf denoted by R in ANNS. -/
abbrev definition_3_89 (X : TopCat.{u}) (R : X.Sheaf CommRingCat.{u}) : RingedSpace.{u} :=
  ⟨⟨X,R.obj⟩,R.property⟩

abbrev locallyRinged (X : TopCat.{u}) (R : X.Sheaf CommRingCat.{u})
    (h : ∀ x, IsLocalRing (TopCat.Presheaf.stalk (C := CommRingCat.{u}) (X := X) R.obj x)) : LocallyRingedSpace.{u} :=
  ⟨definition_3_89 X R,h⟩

abbrev structureSheaf (X : RingedSpace.{u}) := X.sheaf

theorem remark_3_91 (X : LocallyRingedSpace.{u}) (x : X) (z : X.presheaf.stalk x) :
    X.residue x z = 0 ↔ z ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) :=
  IsLocalRing.residue_eq_zero_iff z

theorem local_iff_comap {A B : Type*} [CommRing A] [CommRing B] [IsLocalRing A]
    [IsLocalRing B] (f : A →+* B) :
    IsLocalHom f ↔ (IsLocalRing.maximalIdeal B).comap f = IsLocalRing.maximalIdeal A :=
  (IsLocalRing.local_hom_tfae f).out 1 5

theorem local_iff_mapsTo {A B : Type*} [CommRing A] [CommRing B] [IsLocalRing A]
    [IsLocalRing B] (f : A →+* B) :
    IsLocalHom f ↔ f '' (IsLocalRing.maximalIdeal A : Set A) ⊆ IsLocalRing.maximalIdeal B :=
  (IsLocalRing.local_hom_tfae f).out 1 2

variable {X Y : RingedSpace.{u}}

def definition_3_92 (f : X.carrier ⟶ Y.carrier)
    (sharp : Y.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat f).obj X.sheaf) : X ⟶ Y :=
  InducedCategory.homMk ⟨f,sharp.hom⟩

def sharp (f : X ⟶ Y) :
    Y.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat f.hom.base).obj X.sheaf :=
  ⟨f.hom.c⟩

theorem direct_image (f : X ⟶ Y) (V : Opens Y) :
    ((TopCat.Sheaf.pushforward CommRingCat f.hom.base).obj X.sheaf).obj.obj (op V) =
      X.presheaf.obj (op ((Opens.map f.hom.base).obj V)) := rfl

def localMorph {S T : LocallyRingedSpace.{u}} (f : S.toRingedSpace ⟶ T.toRingedSpace)
    (h : ∀ x, IsLocalHom (f.hom.stalkMap x).hom) : S ⟶ T := LocallyRingedSpace.homMk f h

/-- II.3.93. The inverse image version of the structure morphism. -/
def adjointSharp (f : X ⟶ Y) :
    (TopCat.Sheaf.pullback CommRingCat f.hom.base).obj Y.sheaf ⟶ X.sheaf :=
  ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat f.hom.base).homEquiv _ _).symm
    (sharp f)

theorem remark_3_93 (f : X ⟶ Y) :
    (TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat f.hom.base).homEquiv _ _
      (adjointSharp f) = sharp f :=
  Equiv.apply_symm_apply _ _

end ANNS.ChapterII.Ringed
