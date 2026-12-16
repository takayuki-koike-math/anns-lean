module

public import ANNS.ChapterII.OpenRankRecover

/-! # ANNS II.3.103. The category equivalence for a disjoint open cover. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.OpenRank

open SheafModules.CompactMV.Intrinsic (ambient inc onRing)
open Modules hiding ambient inc
open Descent Descent.Frame RankDescent
universe u
variable {X : RingedSpace.{u}} {W U T D : Opens X}
    {G : (TopCat.of W).Sheaf CommRingCat.{u}}
    {M N : Modules.Mod X} {r s : ℕ}

variable {ι : Type u} {B : ι → Opens X}
    {H : ∀ i, (TopCat.of (B i)).Sheaf CommRingCat.{u}}
    (e : ∀ i, onRing (ring X) (B i) ≅ ring (subspace (H i)))
    (hc : iSup B = ⊤) (hd : Pairwise (fun i j ↦ Disjoint (B i) (B j)))

def separate : Modules.Mod X ⥤ (∀ i, Modules.Mod (subspace (H i))) where
  obj M i := (restrict (e i)).obj M
  map u i := (restrict (e i)).map u
  map_id M := funext fun i ↦ (restrict (e i)).map_id M
  map_comp f g := funext fun i ↦ (restrict (e i)).map_comp f g

def full (hc : iSup B = ⊤) (hd : Pairwise (fun i j ↦ Disjoint (B i) (B j))) :
    (separate e).FullyFaithful where
  preimage := assemble e hc hd
  map_preimage u := funext (restrict_assemble e hc hd u)
  preimage_map f := assemble_split e hc hd f

include hd in
theorem surjective : (separate e).EssSurj where
  mem_essImage F := ⟨combine e F,⟨CategoryTheory.Pi.isoMk (partIso e F hd)⟩⟩

def decomposition (hc : iSup B = ⊤) (hd : Pairwise (fun i j ↦ Disjoint (B i) (B j))) :
    Modules.Mod X ≌ (∀ i, Modules.Mod (subspace (H i))) := by
  letI : (separate e).IsEquivalence :=
    ⟨(full e hc hd).faithful,(full e hc hd).full,surjective e hd⟩
  exact (separate e).asEquivalence

end ANNS.ChapterII.Ringed.OpenRank
