module

public import ANNS.ChapterIII.ClosedStalk

/-! # ANNS III.2.28. Localness, maximal ideal and ambient map -/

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

theorem nontrivial_stalk (p : J.base) : Nontrivial (J.presheaf.stalk p) :=
  letI := J.quot_nontrivial p
  (J.stalkQuotient p).injective.nontrivial

theorem local_stalk (p : J.base) : IsLocalRing (J.presheaf.stalk p) :=
  letI := J.nontrivial_stalk p
  IsLocalRing.of_surjective' _ (J.germRestrict_surjective p)

theorem local_germRestrict (p : J.base) : IsLocalHom (J.germRestrict p) :=
  letI := J.nontrivial_stalk p
  IsLocalHom.of_surjective _ (J.germRestrict_surjective p)

abbrev space : LocallyRingedSpace.{0} := locallyRinged J.base J.sheaf J.local_stalk

def inclusionLRS : J.space ⟶ R.space :=
  localMorph J.ambient J.local_germRestrict

attribute [local instance] local_stalk

theorem maximalIdeal (p : J.base) :
    (IsLocalRing.maximalIdeal (LocalRing R p.val)).map (J.germRestrict p) =
      IsLocalRing.maximalIdeal (J.presheaf.stalk p) :=
  IsLocalRing.map_maximalIdeal_of_surjective (J.germRestrict p) (J.germRestrict_surjective p)

theorem comap_maximalIdeal (p : J.base) :
    (IsLocalRing.maximalIdeal (J.presheaf.stalk p)).comap (J.germRestrict p) =
      IsLocalRing.maximalIdeal (LocalRing R p.val) :=
  (local_iff_comap _).mp (J.local_germRestrict p)

end DefiningIdeal

end ANNS.ChapterIII.ComplexGeometry
