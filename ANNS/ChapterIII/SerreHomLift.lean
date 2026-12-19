module

public import ANNS.ChapterIII.SerreHomRestriction

/-! # ANNS III.2.121. Lifting local module homomorphisms from subspace opens -/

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

variable (f : sec (localHom a M N) P)

def upAt (h : Q ≤ P) : sec M (out Q) →ₗ[R X (out Q)] sec N (out Q) where
  toFun := atOpen f h
  map_add' z w := map_add (atOpen f h) z w
  map_smul' t z := by
    have k := (atOpen f h).map_smul (translate a Q t)
      (show sec ((OpenRank.restrict a).obj M) Q from z)
    change atOpen f h ((translate a Q).symm (translate a Q t) • z) =
      (translate a Q).symm (translate a Q t) • (show sec N (out Q) from atOpen f h z) at k
    rw [RingEquiv.symm_apply_apply] at k
    exact k

def ambientAt (h : T ≤ out P) : sec M T →ₗ[R X T] sec N T :=
  let k := h.trans (out_in P)
  out_inside k ▸ upAt a f (out_order ((out_inside k).le.trans h))

theorem ambientAt_image (h : Q ≤ P) : ambientAt a f (liftLE h) = upAt a f h := by
  suffices H : ∀ D : Opens W, D = Q → ∀ (k : D ≤ P) (e : out D = out Q),
      e ▸ upAt a f k = upAt a f h by
    exact H _ (inside_out Q) _ (out_inside ((liftLE h).trans (out_in P)))
  rintro _ rfl _ _
  rfl

def up : sections M N (out P) := by
  refine ⟨fun i ↦ ambientAt a f i.property, ?_⟩
  intro T D h k z
  obtain ⟨Q,rfl⟩ := exists_out (h.trans (out_in P))
  obtain ⟨L,rfl⟩ := exists_out (k.trans (h.trans (out_in P)))
  dsimp only
  rw [ambientAt_image a f (out_order (k.trans h)),ambientAt_image a f (out_order h)]
  exact InternalHom.natural f (out_order h) (out_order k) z

end ANNS.ChapterIII.ComplexGeometry.Serre.OnOpen
