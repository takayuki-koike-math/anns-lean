module

public import ANNS.ChapterII.OpenRankCounit
public import ANNS.ChapterII.OpenRankProduct

/-! # ANNS II.3.103. Realize any family on disjoint open pieces by a product of direct images. -/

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
    (F : ∀ i, Modules.Mod (subspace (H i)))

abbrev extensions (i : ι) : Modules.Mod X := (extend (e i)).obj (F i)

def combine : Modules.Mod X := ∏ᶜ (extensions e F)

theorem only_off (i j : ι) (P : Opens (B i)) :
    Disjoint (B i) (B j) → Subsingleton (sec (extensions e F j) (out P)) := by
  intro h
  have ht : inside (B j) (out P) ≤ ⊥ := by
    intro x hx
    exact (disjoint_iff.mp h).le (show x.val ∈ B i ⊓ B j from ⟨out_in P hx,x.property⟩)
  exact ⟨fun s t ↦ only_section (X := subspace (H j)) (N := F j) ht s t⟩

def project (i : ι) : (restrict (e i)).obj (combine e F) ⟶ localize (e i) (F i) :=
  (restrict (e i)).map (Pi.π (extensions e F) i)

include hd in
theorem project_iso (i : ι) : IsIso (project e F i) :=
  iso_sections _ fun P ↦
    projected_bijective (extensions e F) (T := out P) i
      fun j hj ↦ only_off e F i j P (hd hj)

def partIso (hd : Pairwise (fun i j ↦ Disjoint (B i) (B j))) (i : ι) :
    (restrict (e i)).obj (combine e F) ≅ F i :=
  letI := project_iso e hd F i
  asIso (project e F i) ≪≫ counitIso (e i) (F i)

end ANNS.ChapterII.Ringed.OpenRank
