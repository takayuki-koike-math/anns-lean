module

public import ANNS.ChapterII.OpenRankRestriction

/-! # ANNS II.3.103. Transport local bases across the subspace restriction functor. -/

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

def chartMap (e : Triv M U r) (h : P ≤ inside W U) :
    sec ((restrict a).obj M) P ≃ₗ[R (subspace G) P] (Fin r → R (subspace G) P) where
  toFun z i := translate a P (e.coord (out_le h) z i)
  invFun t := (e.coord (out_le h)).symm ((translate a P).symm ∘ t)
  left_inv z := by
    change (e.coord (out_le h)).symm _ = z
    rw [LinearEquiv.symm_apply_eq]
    funext i
    exact (translate a P).symm_apply_apply _
  right_inv t := by
    funext i
    change translate a P ((e.coord (out_le h)) ((e.coord (out_le h)).symm ((translate a P).symm ∘ t)) i) = t i
    rw [LinearEquiv.apply_symm_apply]
    exact (translate a P).apply_symm_apply _
  map_add' z y := by
    funext i
    change translate a P (e.coord (out_le h) ((show sec M (out P) from z) + (show sec M (out P) from y)) i) =
      translate a P (e.coord (out_le h) z i) + translate a P (e.coord (out_le h) y i)
    rw [map_add,Pi.add_apply,map_add]
  map_smul' t z := by
    funext i
    change translate a P (e.coord (out_le h) ((translate a P).symm t •
      (show sec M (out P) from z)) i) = t * translate a P (e.coord (out_le h) z i)
    rw [map_smul,Pi.smul_apply,smul_eq_mul,map_mul,RingEquiv.apply_symm_apply]

def chart (e : Triv M U r) : Triv ((restrict a).obj M) (inside W U) r where
  coord h := chartMap a e h
  res {T D} h k z i := by
    change translate a D (e.coord ((liftLE k).trans (out_le h))
      (resM (liftLE k) (show sec M (out T) from z)) i) = _
    rw [e.res,translate_res]
    rfl

def frames (b : Frames M r) : Frames ((restrict a).obj M) r where
  I := b.I
  U i := inside W (b.U i)
  cover := top_unique fun x _ ↦ by
    obtain ⟨i,h⟩ := b.around x.val
    exact Opens.mem_iSup.mpr ⟨i,h⟩
  e i := chart a (b.e i)

theorem rank_restrict (h : Rank M r) : Rank ((restrict a).obj M) r :=
  (frames a (Frames.ofRank h)).rank

theorem finite_restrict (h : FiniteLocallyFree M) : FiniteLocallyFree ((restrict a).obj M) := by
  apply locally_trivial_iff.mpr
  intro x
  obtain ⟨U,hx,r,⟨e⟩⟩ := locally_trivial h x.val
  exact ⟨inside W U,hx,r,⟨chart a e⟩⟩

end ANNS.ChapterII.Ringed.OpenRank
