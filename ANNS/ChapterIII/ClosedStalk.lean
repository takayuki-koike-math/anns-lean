module

public import ANNS.ChapterIII.ClosedInverseImage
public import ANNS.ChapterIII.RestrictionGerms

/-! # ANNS III.2.28. The stalk of a closed subspace as a quotient by the exact ideal -/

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

open TopCat.Presheaf

def germRestrict (p : J.base) : LocalRing R p.val →+* J.presheaf.stalk p :=
  (J.ambient.hom.stalkMap p).hom

theorem germRestrict_apply (p : J.base) (hp : p.val ∈ U) (s : Sections R.space U) :
    J.germRestrict p (R.space.presheaf.germ U p.val hp s) =
      J.presheaf.germ (J.pre U) p hp (J.restriction U s) :=
  PresheafedSpace.stalkMap_germ_apply J.ambient.hom U p hp s

theorem direct_bijective (p : J.base) :
    Function.Bijective (J.presheaf.stalkPushforward CommRingCat J.j p) :=
  (ConcreteCategory.isIso_iff_bijective _).mp
    (stalkPushforward.stalkPushforward_iso_of_isInducing _ Topology.IsInducing.subtypeVal _ _)

theorem germRestrict_surjective (p : J.base) : Function.Surjective (J.germRestrict p) :=
  (J.direct_bijective p).2.comp (RingQuotient.germ_surjective _ J.local_lifts p.val)

theorem germRestrict_ker (p : J.base) : RingHom.ker (J.germRestrict p) = J.atPoint p.val := by
  let i := J.presheaf.stalkPushforward CommRingCat J.j p
  let l := (TopCat.Presheaf.stalkFunctor CommRingCat (X := R.space.toTopCat) p.val).map J.restrictHom
  refine Ideal.ext fun z ↦ ?_
  change i (l z) = 0 ↔ _
  rw [← map_zero i.hom]
  refine ((J.direct_bijective p).1.eq_iff).trans ?_
  rw [RingQuotient.germ_kernel J.restrictHom p.val,J.mem_atPoint]
  simp only [J.kernel_eq]
  rfl

def stalkQuotient (p : J.base) : J.Q p ≃+* J.presheaf.stalk p :=
  (Ideal.quotEquivOfEq (J.germRestrict_ker p).symm).trans
    (RingHom.quotientKerEquivOfSurjective (J.germRestrict_surjective p))

theorem stalkQuotient_mk (p : J.base) (z : LocalRing R p.val) :
    J.stalkQuotient p (Ideal.Quotient.mk _ z) = J.germRestrict p z := rfl

end DefiningIdeal

end ANNS.ChapterIII.ComplexGeometry
