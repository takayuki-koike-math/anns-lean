module

public import ANNS.ChapterII.RingedReconstructIso

/-! # II.3.97. Restriction isomorphisms from open charts -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

namespace ANNS.ChapterII.Ringed


open scoped Manifold ContDiff
open Topology Filter

namespace LocRingSpC
open LocallyRingedSpace.IsOpenImmersion
variable {X Y : LocRingSpC}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


variable {Z : LocRingSpC}
    (f : X ⟶ Z) (g : Y ⟶ Z) [LocallyRingedSpace.IsOpenImmersion f.val]
    [LocallyRingedSpace.IsOpenImmersion g.val]

def sameRange (h : Set.range f.val.base = Set.range g.val.base) : X ≅ Y := by
  let e : X.space ≅ Y.space := {
    hom := lift g.val f.val h.le
    inv := lift f.val g.val h.ge
    hom_inv_id := by
      apply (cancel_mono f.val).mp
      rw [Category.assoc,lift_fac,lift_fac,Category.id_comp]
    inv_hom_id := by
      apply (cancel_mono g.val).mp
      rw [Category.assoc,lift_fac,lift_fac,Category.id_comp] }
  apply isoOfCompatible e
  intro z
  exact (congrArg (e.hom.c.app (op ⊤)) (g.property z).symm).trans
    ((congrArg (fun j : X.space ⟶ Z.space ↦
      (show Sections X.space ⊤ from j.c.app (op ⊤) (Z.scalar z)))
      (lift_fac g.val f.val h.le)).trans (f.property z))

theorem locallyEuclidean_of_patches (a : ∀ p : X.space, Patch X E p) : X.LocallyEuclidean E := by
  intro p
  let U : Opens X.space := ⟨(a p).chart.source,(a p).chart.open_source⟩
  have : LocallyRingedSpace.IsOpenImmersion (inclusion X U).val :=
    LocallyRingedSpace.IsOpenImmersion.ofRestrict _ _
  refine ⟨U,(a p).V,(a p).center_mem,⟨sameRange (inclusion X U) (a p).i ?_⟩⟩
  refine Eq.trans ?_ (a p).source
  ext t
  exact ⟨fun ⟨x,hx⟩ ↦ hx ▸ x.property,fun h ↦ ⟨⟨t,h⟩,rfl⟩⟩

theorem locallyEuclidean_iff_patches :
    X.LocallyEuclidean E ↔ Nonempty (∀ p : X.space, Patch X E p) :=
  ⟨fun h ↦ ⟨h.patches⟩,fun ⟨a⟩ ↦ locallyEuclidean_of_patches a⟩

end LocRingSpC
end ANNS.ChapterII.Ringed
