module

public import ANNS.ChapterII.OpenRankAssemble

/-! # ANNS II.3.103. Restriction to disjoint opens is fully faithful, also for isomorphisms. -/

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

include hc in
theorem hom_ext {f g : M ⟶ N} (h : ∀ i, (restrict (e i)).map f = (restrict (e i)).map g) :
    f = g := by
  ext V s
  apply sec_ext hc
  intro i
  let k : V.unop ⊓ B i ≤ V.unop := inf_le_left
  let l : V.unop ⊓ B i ≤ B i := inf_le_right
  refine (PresheafOfModules.naturality_apply f.val (homOfLE k).op s).symm.trans
    (Eq.trans ?_ (PresheafOfModules.naturality_apply g.val (homOfLE k).op s))
  exact (onAmbient_map (e i) f l (resM k s)).symm.trans
    ((congrArg (fun u ↦ onAmbient (e i) u l (resM k s)) (h i)).trans
      (onAmbient_map (e i) g l (resM k s)))

theorem restrict_assemble (u : Family e M N) (i : ι) :
    (restrict (e i)).map (assemble e hc hd u) = u i := by
  ext V s
  have k := assemble_apply e hc hd u i (out_in V.unop) s
  rw [onAmbient_image] at k
  exact k

theorem assemble_split (f : M ⟶ N) : assemble e hc hd (splitMap e f) = f :=
  hom_ext e hc (restrict_assemble e hc hd (splitMap e f))

def homEquiv (hc : iSup B = ⊤) (hd : Pairwise (fun i j ↦ Disjoint (B i) (B j))) :
    (M ⟶ N) ≃ Family e M N where
  toFun := splitMap e
  invFun := assemble e hc hd
  left_inv f := assemble_split e hc hd f
  right_inv u := funext (restrict_assemble e hc hd u)

def isoEquiv (hc : iSup B = ⊤) (hd : Pairwise (fun i j ↦ Disjoint (B i) (B j))) :
    (M ≅ N) ≃ (∀ i, (restrict (e i)).obj M ≅ (restrict (e i)).obj N) where
  toFun u i := (restrict (e i)).mapIso u
  invFun u :=
    { hom := assemble e hc hd (fun i ↦ (u i).hom)
      inv := assemble e hc hd (fun i ↦ (u i).inv)
      hom_inv_id := hom_ext e hc fun i ↦ by
        rw [Functor.map_comp,CategoryTheory.Functor.map_id,restrict_assemble,restrict_assemble]
        exact (u i).hom_inv_id
      inv_hom_id := hom_ext e hc fun i ↦ by
        rw [Functor.map_comp,CategoryTheory.Functor.map_id,restrict_assemble,restrict_assemble]
        exact (u i).inv_hom_id }
  left_inv u := Iso.ext (assemble_split e hc hd u.hom)
  right_inv u := funext fun i ↦ Iso.ext (restrict_assemble e hc hd _ i)

end ANNS.ChapterII.Ringed.OpenRank
