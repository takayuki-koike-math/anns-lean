module

public import ANNS.ChapterIII.SubmanifoldRestriction
public import ANNS.ChapterIII.RestrictionGerms

/-! # ANNS Mini-Exercise III.2.8(ii). Stalkwise kernel, surjectivity and the local ring quotient -/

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

open TopCat.Presheaf

def germRestrict (p : S) :
    A.object.space.presheaf.stalk p.val →+* h.atlas.object.space.presheaf.stalk p :=
  (h.inclusionMap.val.stalkMap p).hom

theorem germRestrict_apply (hp : p.val ∈ U) (s : A.Ring U) :
    h.germRestrict p (A.object.space.presheaf.germ U p.val hp s) =
      h.atlas.object.space.presheaf.germ (pre S U) p hp (h.restriction U s) :=
  PresheafedSpace.stalkMap_germ_apply h.inclusionMap.val.toHom U p hp s

theorem direct_bijective (p : S) :
    Function.Bijective (h.atlas.object.space.presheaf.stalkPushforward CommRingCat
      (j (S := S)) p) :=
  (ConcreteCategory.isIso_iff_bijective _).mp
    (stalkPushforward.stalkPushforward_iso_of_isInducing _ Topology.IsInducing.subtypeVal _ _)

theorem germRestrict_surjective (p : S) : Function.Surjective (h.germRestrict p) :=
  (h.direct_bijective p).2.comp (RingQuotient.germ_surjective _ h.local_lifts p.val)

abbrev stalkIdeal (p : S) := RingHom.ker (h.germRestrict p)

theorem mem_stalkIdeal (p : S) (z : A.object.space.presheaf.stalk p.val) :
    z ∈ h.stalkIdeal p ↔
      ∃ (U : Opens X) (hp : p.val ∈ U) (s : A.Ring U), s ∈ (A.ideal S).obj (op U) ∧
        A.object.space.presheaf.germ U p.val hp s = z := by
  let F := h.atlas.object.space.presheaf
  let i := F.stalkPushforward CommRingCat (j (S := S)) p
  let l := (stalkFunctor CommRingCat (X := TopCat.of X) p.val).map h.restrictHom
  change i (l z) = 0 ↔ _
  rw [← map_zero i.hom]
  refine ((h.direct_bijective p).1.eq_iff).trans ?_
  rw [RingQuotient.germ_kernel h.restrictHom p.val]
  exact exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun s ↦
    and_congr_left' (h.kernel_iff s)

def stalkQuotient (p : S) :
    (A.object.space.presheaf.stalk p.val ⧸ h.stalkIdeal p) ≃+*
      h.atlas.object.space.presheaf.stalk p :=
  RingHom.quotientKerEquivOfSurjective (h.germRestrict_surjective p)

end IsSubmanifold

end ANNS.ChapterIII.ComplexGeometry
