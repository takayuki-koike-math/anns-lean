module

public import ANNS.ChapterIII.GlobalEquations

/-! # ANNS III.2.31. Testing a map into a closed subspace on germs and local generators -/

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

variable (u : T ⟶ R)

theorem vanishes_stalk :
    J.Vanishes u ↔ ∀ p : T.space, J.atPoint (u.val.base p) ≤ RingHom.ker (u.val.stalkMap p).hom := by
  constructor
  · intro h p z hz
    obtain ⟨U,hp,s,hs,rfl⟩ := (J.mem_atPoint z).mp hz
    change u.val.stalkMap p (R.space.presheaf.germ U _ hp s) = 0
    exact (PresheafedSpace.stalkMap_germ_apply u.val.toHom U p hp s).trans
      ((congrArg (T.space.presheaf.germ _ p hp) (h U s hs)).trans
        (map_zero (T.space.presheaf.germ _ p hp).hom))
  intro h U s hs
  apply TopCat.Presheaf.section_ext T.space.sheaf ((Opens.map u.val.base).obj U)
  intro p hp
  exact (PresheafedSpace.stalkMap_germ_apply u.val.toHom U p hp s).symm.trans
    ((show u.val.stalkMap p (R.space.presheaf.germ U _ hp s) = 0 from
      h p (J.germ_mem hp hs)).trans (map_zero (T.space.presheaf.germ _ p hp).hom).symm)

theorem vanishes_generators (s : Fin n → Sec J.asModule U) (hs : Spans J.asModule s)
    (hu : ∀ p : T.space, u.val.base p ∈ U) :
    J.Vanishes u ↔ ∀ (p : T.space) (i : Fin n), u.val.stalkMap p
      (R.space.presheaf.germ U _ (hu p) (s i).val) = 0 := by
  rw [J.vanishes_stalk]
  refine forall_congr' fun p ↦ ?_
  rw [J.atPoint_span s hs (hu p),Ideal.span_le,Set.range_subset_iff]
  rfl

theorem vanishes_generated (s : Fin n → Sections R.space ⊤) :
    (generated (R := R) s).Vanishes u ↔ ∀ (p : T.space) (i : Fin n),
      u.val.stalkMap p (R.space.presheaf.germ ⊤ (u.val.base p) trivial (s i)) = 0 :=
  (generated (R := R) s).vanishes_generators u _ (span_generators (asSections (R := R) s))
    (fun _ ↦ trivial)

end DefiningIdeal

end ANNS.ChapterIII.ComplexGeometry
