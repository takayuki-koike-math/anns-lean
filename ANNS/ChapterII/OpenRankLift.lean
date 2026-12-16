module

public import ANNS.ChapterII.OpenRankConstant
public import ANNS.ChapterII.OpenRankMap

/-! # ANNS II.3.103. Lift a trivialization from the subspace back to ambient opens. -/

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

variable (b : Triv ((restrict a).obj M) P r)

theorem translate_symm_res (k : L ≤ Q) (t : R (subspace G) Q) :
    (translate a L).symm (resR (X := subspace G) k t) =
      resR (liftLE k) ((translate a Q).symm t) := by
  rw [RingEquiv.symm_apply_eq,translate_res,RingEquiv.apply_symm_apply]

def liftCoord (h : Q ≤ P) : sec M (out Q) ≃ₗ[R X (out Q)] (Fin r → R X (out Q)) where
  toFun z i := (translate a Q).symm (b.coord h z i)
  invFun y := (b.coord h).symm (translate a Q ∘ y)
  left_inv z := by
    change (b.coord h).symm _ = z
    rw [LinearEquiv.symm_apply_eq]
    funext i
    exact (translate a Q).apply_symm_apply _
  right_inv t := by
    funext i
    change (translate a Q).symm ((b.coord h) ((b.coord h).symm (translate a Q ∘ t)) i) = t i
    rw [LinearEquiv.apply_symm_apply]
    exact (translate a Q).symm_apply_apply _
  map_add' z w := by
    funext i
    change (translate a Q).symm (b.coord h ((show sec ((restrict a).obj M) Q from z) +
      (show sec ((restrict a).obj M) Q from w)) i) =
      (translate a Q).symm (b.coord h z i) + (translate a Q).symm (b.coord h w i)
    rw [map_add,Pi.add_apply,map_add]
  map_smul' t z := by
    funext i
    have e := congrFun ((b.coord h).map_smul (translate a Q t) z) i
    rw [Pi.smul_apply,smul_eq_mul] at e
    change b.coord h ((translate a Q).symm (translate a Q t) • z) i = _ at e
    rw [RingEquiv.symm_apply_apply] at e
    change (translate a Q).symm (b.coord h (t • z) i) = t * (translate a Q).symm (b.coord h z i)
    rw [e,map_mul,RingEquiv.symm_apply_apply]

def inView (h : T ≤ out P) : sec M T ≃ₗ[R X T] (Fin r → R X T) :=
  let k := h.trans (out_in P)
  out_inside k ▸ liftCoord a b (out_order ((out_inside k).le.trans h))

theorem inView_eq (h : Q ≤ P) : inView a b (liftLE h) = liftCoord a b h := by
  suffices H : ∀ (D : Opens W), D = Q → ∀ (k : D ≤ P) (e : out D = out Q),
      e ▸ liftCoord a b k = liftCoord a b h by
    exact H _ (inside_out Q) _ (out_inside ((liftLE h).trans (out_in P)))
  rintro _ rfl _ _
  rfl

def lift : Triv M (out P) r where
  coord h := inView a b h
  res {T D} h k z i := by
    obtain ⟨Q,rfl⟩ := exists_out (h.trans (out_in P))
    obtain ⟨L,rfl⟩ := exists_out (k.trans (h.trans (out_in P)))
    rw [inView_eq a b (out_order (k.trans h)),inView_eq a b (out_order h)]
    exact (congrArg (translate a L).symm (b.res (out_order h) (out_order k) z i)).trans
      (translate_symm_res a (out_order k) _)

end ANNS.ChapterII.Ringed.OpenRank
