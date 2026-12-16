module

public import ANNS.ChapterII.RankDescentLevel
public import ANNS.ChapterII.RingedRankDimension

/-! # ANNS II.3.103. Pointwise ranks and residue-field dimensions without a constant rank assumption. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.RankDescent

open Modules Descent Descent.Frame
open Matrix
universe u
variable {X : RingedSpace.{u}} {U V W T D : Opens X} {M N P : Modules.Mod X} {r s t : ℕ}

open Twist
open InternalHom (homSheaf dual dual_finite)

section
variable [∀ x : X, Nontrivial (X.presheaf.stalk x)] (h : FiniteLocallyFree M)
    (k : FiniteLocallyFree N) (x : X)

theorem rank_iso (u : M ≅ N) : rank h x = rank k x := by
  obtain ⟨U,hx,⟨e⟩⟩ := exists_frame k x
  exact (e.transport u).rank_eq h hx

theorem rank_dual : rank (dual_finite h) x = rank h x := by
  obtain ⟨U,hx,⟨e⟩⟩ := exists_frame h x
  exact e.dual.rank_eq _ hx

theorem rank_hom : rank (hom_finite h k) x = rank h x * rank k x := by
  obtain ⟨U,hx,⟨e⟩⟩ := exists_frame h x
  obtain ⟨V,hy,⟨f⟩⟩ := exists_frame k x
  exact (e.hom f).rank_eq _ ⟨hx,hy⟩

theorem rank_tensor : rank (tensor_finite h k) x = rank h x * rank k x := by
  rw [rank_iso _ (hom_finite (dual_finite k) h) _ (tensorHom M k),
    rank_hom (dual_finite k) h x,rank_dual k x,Nat.mul_comm]

end

open Twist.Fiber
variable {Y : LocallyRingedSpace.{u}} {F G : Modules.Mod Y.toRingedSpace}
    (p : FiniteLocallyFree F) (q : FiniteLocallyFree G) (y : Y)

include p in
theorem dimension_dual : dimension (dual F) y = dimension F y :=
  (rank_eq_finrank_fiber (dual_finite p) y).symm.trans
    ((rank_dual p y).trans (rank_eq_finrank_fiber p y))

include p q in
theorem dimension_hom : dimension (homSheaf F G) y = dimension F y * dimension G y :=
  (rank_eq_finrank_fiber (hom_finite p q) y).symm.trans
    ((rank_hom p q y).trans (congrArg₂ (· * ·) (rank_eq_finrank_fiber p y)
      (rank_eq_finrank_fiber q y)))

include p q in
theorem dimension_tensor :
    dimension ((Modules.tensor G).obj F) y = dimension F y * dimension G y :=
  (rank_eq_finrank_fiber (tensor_finite p q) y).symm.trans
    ((rank_tensor p q y).trans (congrArg₂ (· * ·) (rank_eq_finrank_fiber p y)
      (rank_eq_finrank_fiber q y)))

end ANNS.ChapterII.Ringed.RankDescent
