module

public import ANNS.ChapterIII.SliceQuotient
public import ANNS.ChapterIII.InverseImageCriterion

/-! # ANNS Mini-Exercise III.2.8(ii). Restriction induces j⁻¹(O_X/I_Y) ≅ O_Y -/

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

open Atlas Slice

variable {A : Atlas X} {B : Atlas Y} {S : Set X} {p q : S} {r s : ℕ}

namespace IsSubmanifold

variable (h : IsSubmanifold A S)

variable {U V : Opens X} {x : X}

abbrev quotientSpace : RingedSpace.{0} := definition_3_89 (TopCat.of X) h.quotient

def toQuotient : h.atlas.object.space.toRingedSpace ⟶ h.quotientSpace :=
  definition_3_92 (j (S := S)) h.quotientIso.hom

theorem sharp_iso : IsIso (adjointSharp h.toQuotient) :=
  inverse_image_of_inducing h.toQuotient Topology.IsInducing.subtypeVal
    (((TopCat.Sheaf.forget CommRingCat (TopCat.of X)).mapIso h.quotientIso).isIso_hom)

def restrictionIso :
    (TopCat.Sheaf.pullback CommRingCat (j (S := S))).obj h.quotient ≅
      h.atlas.object.space.sheaf :=
  letI := h.sharp_iso
  asIso (adjointSharp h.toQuotient)

theorem restrictionIso_adjoint :
    (TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat (j (S := S))).homEquiv _ _
      h.restrictionIso.hom = h.quotientIso.hom :=
  remark_3_93 h.toQuotient

theorem restrictionIso_project :
    h.project ≫ ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat (j (S := S))).homEquiv
      _ _ h.restrictionIso.hom).hom = h.restrictHom := by
  rw [h.restrictionIso_adjoint,h.quotientIso_project]

end IsSubmanifold

/-- The quotient is the sheafification of U ↦ O_X(U) / I_Y(U).
The indicated map is the adjoint of the map induced by restriction. -/
def mini_exercise_2_8_ii (h : IsSubmanifold A S) :
    (TopCat.Sheaf.pullback CommRingCat (IsSubmanifold.j (S := S))).obj h.quotient ≅
      h.atlas.object.space.sheaf := h.restrictionIso

end ANNS.ChapterIII.ComplexGeometry
