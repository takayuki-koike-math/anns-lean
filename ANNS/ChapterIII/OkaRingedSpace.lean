module

public import ANNS.ChapterIII.ModelStalk
public import Oka.AnalyticSpaceLocal
public import Oka.AnalyticSpaceTensorObject

/-! # ANNS III.2.167 and III.2.170. Turning an analytic space into a locally ringed space over ℂ -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.OkaSpace

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Set
open Coherence
open Oka Oka.Grauert Oka.Grauert.AnalyticSpace
variable {X Y Z : AnalyticSpace}

abbrev presheaf (X : AnalyticSpace) : (TopCat.of X).Presheaf CommRingCat.{0} :=
  Tensor.rings X

/-- Keep the structure sheaf on every open, including the nilpotents. -/
abbrev sheaf (X : AnalyticSpace) : (TopCat.of X).Sheaf CommRingCat.{0} :=
  ⟨presheaf X,(TopCat.Presheaf.isSheaf_iff_isSheaf_comp' (forget CommRingCat.{0})
    (presheaf X)).mpr
      ((TopCat.Presheaf.isSheaf_iff_isSheaf_comp' (X := TopCat.of X) (forget RingCat.{0}) X.R.obj).mp X.R.property)⟩

def atStalk (X : AnalyticSpace) (x : X) :
    (presheaf X).stalk x ≃+* X.LocalRing x :=
  (preservesColimitIso (forget₂ CommRingCat RingCat.{0})
    ((OpenNhds.inclusion (X := TopCat.of X) x).op ⋙ (presheaf X))).ringCatIsoToRingEquiv

theorem atStalk_germ {U : Opens X} {x : X} (hx : x ∈ U) (s : Oka.Transfer.Coeff X.R U) :
    atStalk X x ((presheaf X).germ U x hx s) = germR X.R hx s :=
  ConcreteCategory.congr_hom (ι_preservesColimitIso_hom (forget₂ CommRingCat RingCat.{0})
    ((OpenNhds.inclusion (X := TopCat.of X) x).op ⋙ (presheaf X)) (op ⟨U,hx⟩)) s

theorem local_stalk (X : AnalyticSpace) (x : X) : IsLocalRing ((presheaf X).stalk x) :=
  let := (atStalk X x).symm.injective.nontrivial
  IsLocalRing.of_surjective' (atStalk X x).symm.toRingHom (atStalk X x).symm.surjective

abbrev space (X : AnalyticSpace) : LocallyRingedSpace.{0} :=
  locallyRinged (TopCat.of X) (sheaf X) (local_stalk X)

theorem residue_surj (X : AnalyticSpace) (x : X) :
    Function.Surjective (((space X).Γevaluation x).hom.comp X.scalars) := by
  let := local_stalk X x
  intro c
  obtain ⟨s,rfl⟩ := IsLocalRing.residue_surjective (R := (presheaf X).stalk x) c
  let z := X.residue x (atStalk X x s)
  refine ⟨z,?_⟩
  change (space X).residue x ((presheaf X).germ ⊤ x trivial (X.scalars z)) =
    (space X).residue x s
  rw [← sub_eq_zero,← map_sub,remark_3_91]
  intro k
  apply (Oka.Grauert.StalkRing.unit_iff X.T X.atlas _).mp (k.map (atStalk X x))
  rw [map_sub,atStalk_germ]
  change X.residue x (X.scalarAt x z - atStalk X x s) = 0
  rw [map_sub,X.residue_scalar,sub_self]

abbrev object (X : AnalyticSpace) : LocRingSpC :=
  ⟨space X,X.scalars,residue_surj X⟩

theorem structure_eq (X : AnalyticSpace) :
    structureSheaf (object X) = X.R := rfl

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.OkaSpace


