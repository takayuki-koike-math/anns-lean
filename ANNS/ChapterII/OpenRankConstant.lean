module

public import ANNS.ChapterII.OpenRankChart

/-! # ANNS II.3.103. Constant rank on a subspace, computed from the ambient rank function. -/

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

open Twist
variable [∀ x : X, Nontrivial (X.presheaf.stalk x)] (h : FiniteLocallyFree M)

def constantFrames (k : ∀ x : W, rank h x.val = r) :
    Frames ((restrict a).obj M) r := by
  choose U hu b using fun x : W ↦ exists_frame h x.val
  refine ⟨W,fun x ↦ inside W (U x),
    top_unique fun x _ ↦ Opens.mem_iSup.mpr ⟨x,hu x⟩,?_⟩
  intro x
  rw [← k x]
  exact chart a (b x).some

theorem rank_of_constant (k : ∀ x : W, rank h x.val = r) : Rank ((restrict a).obj M) r :=
  (constantFrames a h k).rank

variable [∀ x : subspace G, Nontrivial ((subspace G).presheaf.stalk x)]

theorem rank_restrict_eq (x : W) :
    rank (finite_restrict a h) x = rank h x.val := by
  obtain ⟨U,hx,⟨e⟩⟩ := exists_frame h x.val
  exact (chart a e).rank_eq (finite_restrict a h) (x := x) hx

theorem rank_restrict_iff :
    Rank ((restrict a).obj M) r ↔ ∀ x : W, rank h x.val = r := by
  rw [rank_iff_constant (finite_restrict a h)]
  exact forall_congr' fun x ↦ by rw [rank_restrict_eq]

theorem level_iff :
    Rank ((restrict a).obj M) r ↔ W ≤ level h r := by
  rw [rank_restrict_iff a h]
  exact ⟨fun k x hx ↦ k ⟨x,hx⟩,fun k x ↦ k x.property⟩

end ANNS.ChapterII.Ringed.OpenRank
