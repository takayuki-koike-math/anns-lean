module

public import ANNS.ChapterIII.ClosedWindow

/-! # ANNS III.2.34. Membership of a restricted germ is exactly vanishing on the quotient -/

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

namespace LocalCoordinates

open Atlas

variable {Ω : Opens (H n)} {Δ : Opens (H m)}

open LocalComparison

variable (J : DefiningIdeal R) (U : Opens R.space)

def idealAt (x : U) : Ideal (LocalRing (R.restrict U) x) :=
  Ideal.comap (down U x).toRingHom (J.atPoint x.val)

theorem inside_kernel (p : J.pre U) :
    RingHom.ker ((inside J U).val.stalkMap p).hom =
      idealAt J U ((inside J U).val.base p) := by
  have he : ∀ z, (ambient J U).val.stalkMap p z = 0 ↔
      z ∈ J.atPoint ((ambient J U).val.base p) := ambient_kernel J U p
  rw [← inside_comp,LocRingSpC.comp_stalk] at he
  let x : U := (inside J U).val.base p
  apply Ideal.ext
  intro z
  change (inside J U).val.stalkMap p z = 0 ↔ down U x z ∈ J.atPoint x.val
  refine Iff.trans ?_ (he (down U x z))
  change _ ↔ (inside J U).val.stalkMap p ((down U x).symm (down U x z)) = 0
  rw [RingEquiv.symm_apply_apply]

theorem idealAt_off (x : U) (hx : x.val ∉ J.support) : idealAt J U x = ⊤ := by
  rw [idealAt,J.off_support hx]
  exact Ideal.comap_top

theorem inside_range : Set.range (inside J U).val.base =
    {x : U | x.val ∈ J.support} := by
  ext x
  constructor
  · rintro ⟨p,rfl⟩
    rw [inside_base J U p]
    exact p.val.property
  exact fun h ↦ ⟨⟨⟨x.val,h⟩,x.property⟩,inside_base J U _⟩

end LocalCoordinates

end ANNS.ChapterIII.ComplexGeometry
