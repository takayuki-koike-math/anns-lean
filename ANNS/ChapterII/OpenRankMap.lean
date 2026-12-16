module

public import ANNS.ChapterII.OpenRankRestriction

/-! # ANNS II.3.103. Compute local morphisms on all ambient opens contained in the subspace. -/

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

variable (a : onRing (ring X) W ≅ ring (subspace G))
    {P Q L : Opens W}

theorem out_in (P : Opens W) : out P ≤ W := by
  rintro _ ⟨x,_,rfl⟩
  exact x.property

theorem out_inside (h : T ≤ W) : out (inside W T) = T :=
  le_antisymm (out_le le_rfl) (fun x hx ↦ ⟨⟨x,h hx⟩,hx,rfl⟩)

theorem exists_out (h : T ≤ W) : ∃ P : Opens W, out P = T :=
  ⟨inside W T,out_inside h⟩

theorem out_order (h : out Q ≤ out P) : Q ≤ P := by
  rw [← inside_out P]
  exact fun _ hx ↦ h (out_mem hx)

variable (u : (restrict a).obj M ⟶ (restrict a).obj N)

def onImage (P : Opens W) : sec M (out P) →ₗ[R X (out P)] sec N (out P) where
  toFun := u.val.app (op P)
  map_add' := map_add _
  map_smul' t z := by
    have k := (u.val.app (op P)).hom.map_smul (translate a P t) z
    change u.val.app (op P) ((translate a P).symm (translate a P t) •
      (show sec M (out P) from z)) =
        (translate a P).symm (translate a P t) • (show sec N (out P) from u.val.app (op P) z) at k
    rw [RingEquiv.symm_apply_apply] at k
    exact k

def onAmbient (h : T ≤ W) : sec M T →ₗ[R X T] sec N T :=
  (out_inside h) ▸ onImage a u (inside W T)

theorem onAmbient_image (P : Opens W) :
    onAmbient a u (out_in P) = onImage a u P := by
  suffices H : ∀ (Q : Opens W), Q = P → ∀ e : out Q = out P,
      e ▸ onImage a u Q = onImage a u P by
    exact H _ (inside_out P) (out_inside (out_in P))
  rintro _ rfl _
  rfl

theorem onAmbient_res (h : T ≤ W) (k : D ≤ T) (s : sec M T) :
    resM k (onAmbient a u h s) = onAmbient a u (k.trans h) (resM k s) := by
  obtain ⟨P,rfl⟩ := exists_out h
  obtain ⟨Q,rfl⟩ := exists_out (k.trans h)
  rw [onAmbient_image,onAmbient_image]
  exact (PresheafOfModules.naturality_apply u.val (homOfLE (out_order k)).op s).symm

end ANNS.ChapterII.Ringed.OpenRank
