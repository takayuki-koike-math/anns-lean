module

public import ANNS.ChapterIII.ClosedLocalLifts
public import ANNS.ChapterIII.InverseImageCriterion

/-! # ANNS III.2.28. The inverse image isomorphism in (156) and its adjunction -/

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

abbrev ringed : RingedSpace.{0} := definition_3_89 J.base J.sheaf

def ambient : J.ringed ⟶ R.space.toRingedSpace :=
  definition_3_92 J.j (ObjectProperty.homMk J.restrictHom)

abbrev quotientSpace : RingedSpace.{0} := definition_3_89 R.space.toTopCat J.quotient

def toQuotient : J.ringed ⟶ J.quotientSpace :=
  definition_3_92 J.j J.quotientIso.hom

theorem sharp_iso : IsIso (adjointSharp J.toQuotient) :=
  inverse_image_of_inducing J.toQuotient Topology.IsInducing.subtypeVal
    (((TopCat.Sheaf.forget CommRingCat R.space.toTopCat).mapIso J.quotientIso).isIso_hom)

def restrictionIso :
    (TopCat.Sheaf.pullback CommRingCat J.j).obj J.quotient ≅
      J.sheaf :=
  letI := J.sharp_iso
  asIso (adjointSharp J.toQuotient)

theorem restrictionIso_adjoint :
    (TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat J.j).homEquiv _ _
      J.restrictionIso.hom = J.quotientIso.hom :=
  remark_3_93 J.toQuotient

theorem restrictionIso_project :
    J.project ≫ ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat J.j).homEquiv
      _ _ J.restrictionIso.hom).hom = J.restrictHom := by
  rw [J.restrictionIso_adjoint,J.quotientIso_project]


end DefiningIdeal

end ANNS.ChapterIII.ComplexGeometry
