module

public import ANNS.ChapterIII.SerreHomLift
public import ANNS.ChapterII.OpenRankCounit

/-! # ANNS III.2.121. Restriction isomorphism for the sheaf of homomorphisms -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterIII.ComplexGeometry.Serre.OnOpen

open ANNS.ChapterII ANNS.ChapterII.Ringed
open SheafModules.CompactMV.Intrinsic (onRing)
open Modules Descent Descent.Frame OpenRank
open InternalHom (sections atOpen homSheaf)
universe u
variable {X : RingedSpace.{u}} {W U T D : Opens X}
    {G : (TopCat.of W).Sheaf CommRingCat.{u}}
    {M N : Modules.Mod X}
variable (a : onRing (ring X) W ≅ ring (subspace G))
    {P Q L : Opens W}

theorem up_down (f : sections M N (out P)) :
    up a ((down (M := M) (N := N) a P) f) = f := by
  apply InternalHom.ext
  intro T h z
  obtain ⟨Q,rfl⟩ := exists_out (h.trans (out_in P))
  change ambientAt a (down (M := M) (N := N) a P f) (liftLE (out_order h)) z = _
  rw [ambientAt_image a _ (out_order h)]
  rfl

theorem down_up (f : sec (localHom a M N) P) :
    down (M := M) (N := N) a P (up a f) = f := by
  apply InternalHom.ext
  intro Q h z
  change ambientAt a f (liftLE h) z = _
  rw [ambientAt_image]
  rfl

def homIso (M N : Modules.Mod X) :
    (OpenRank.restrict a).obj (homSheaf M N) ≅ localHom a M N :=
  letI := iso_sections (compare a M N) (fun P ↦
    ⟨Function.LeftInverse.injective (g := fun f ↦ up (P := P) (M := M) (N := N) a f)
      (fun s ↦ up_down a s),
      fun f ↦ ⟨up a f,down_up a f⟩⟩)
  asIso (compare a M N)

end ANNS.ChapterIII.ComplexGeometry.Serre.OnOpen
