module

public import ANNS.ChapterI.GreeneInfiniteFamilies

/-! # Enumerating the pieces of a locally finite colour without repetitions
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.GreeneWu
open EllipticLocal CoordinatePDE

open Metric
variable {M : Type*} [TopologicalSpace M] {K L U V D : Set M}


variable {S T : Set (Set M)}

theorem Admissible.countable (h : Admissible S) (X : CompactExhaustion M) : S.Countable := by
  refine (countable_iUnion (fun i ↦ (h.finite _ (X.isCompact i)).countable)).mono ?_
  intro D hd
  obtain ⟨x,hx⟩ := (h.connected D hd).nonempty
  obtain ⟨i,hi⟩ := X.exists_mem x
  exact mem_iUnion.mpr ⟨i,hd,x,hx,hi⟩

theorem Admissible.colour (h : Admissible S) (hs : Separated S)
    (hi : S.Infinite) (X : CompactExhaustion M) :
    ∃ C : Colour M,∀ D ∈ S,∃ i,C.part i = D := by
  let : Countable S := (h.countable X).to_subtype
  let : Infinite S := hi.to_subtype
  obtain ⟨d⟩ := nonempty_denumerable S
  let e : ℕ ≃ S := (Denumerable.eqv _).symm
  let g (i : ℕ) := (e i).val
  have he : Injective g := Subtype.val_injective.comp e.injective
  have hg (i) : g i ∈ S := (e i).property
  let C : Colour M := {
    part := g
    compact := fun i ↦ h.compact _ (hg i)
    connected := fun i ↦ h.connected _ (hg i)
    separate := fun i j hne ↦ (hs _ (hg i) _ (hg j)).resolve_left (fun h ↦ hne (he h))
    finite := fun _ hk ↦ ((h.finite _ hk).preimage he.injOn).subset fun i hi ↦ ⟨hg i,hi⟩
    nonseparating := fun i ↦ h.removable _ (hg i)
  }
  exact ⟨C,fun D hd ↦ ⟨e.symm ⟨D,hd⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩⟩

end ANNS.GreeneWu
