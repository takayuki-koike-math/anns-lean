module

public import ANNS.ChapterIII.ComplexSpaceMaps
public import ANNS.ChapterIII.ManifoldLocalRings

/-! # ANNS III.2.34. Local Noetherianity on models and all complex spaces from III.1.32 -/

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

def LocallyNoetherian (R : LocRingSpC) := ∀ p : R.space, IsNoetherianRing (LocalRing R p)

theorem Modeled.noetherian (h : Modeled R) : LocallyNoetherian R :=
  fun p ↦ (h.patches p).noetherian

theorem DefiningIdeal.noetherian (J : DefiningIdeal R) (h : LocallyNoetherian R) :
    LocallyNoetherian J.object := by
  intro p
  let := h p.val
  exact isNoetherianRing_of_surjective _ _ (J.germRestrict p) (J.germRestrict_surjective p)

theorem LocallyNoetherian.open_source (h : LocallyNoetherian T) (f : R ⟶ T)
    [LocallyRingedSpace.IsOpenImmersion f.val] : LocallyNoetherian R := by
  intro p
  let e := openStalk f p
  let := h (f.val.base p)
  exact isNoetherianRing_of_surjective _ _ e.toRingHom e.surjective

theorem LocallyNoetherian.restrict (h : LocallyNoetherian R) (U : Opens R.space) :
    LocallyNoetherian (R.restrict U) :=
  let := OpenLift.incl_open R U
  h.open_source (LocRingSpC.inclusion R U)

theorem IsComplexSpace.noetherian (h : IsComplexSpace R) : LocallyNoetherian R := by
  intro p
  obtain ⟨D,hp,n,Ω,J,_,⟨e⟩⟩ := h.chart p
  have : LocallyRingedSpace.IsOpenImmersion e.hom.val :=
    inferInstanceAs (LocallyRingedSpace.IsOpenImmersion (LocRingSpC.forget.mapIso e).hom)
  have ht := (J.noetherian (Atlas.domain Ω).modeled.noetherian).open_source e.hom
  let := OpenLift.incl_open R D
  let a := (openStalk (LocRingSpC.inclusion R D) ⟨p,hp⟩).symm
  let := ht ⟨p,hp⟩
  exact isNoetherianRing_of_surjective _ _ a.toRingHom a.surjective

end ANNS.ChapterIII.ComplexGeometry
