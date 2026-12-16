module

public import ANNS.ChapterII.FramePullbackCoefficients
public import ANNS.ChapterII.RankDescentLevel
public import ANNS.ChapterII.RankDescentLine

/-! # ANNS II.3.99, II.3.103–104. Pullback preserves finite local freeness and the entire rank profile. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.FramePullback

open Modules Descent Descent.Frame RankDescent PullbackStalk Twist.LocalCoordinates
open scoped TensorProduct Classical
universe u
variable {X Y : RingedSpace.{u}} (f : X ⟶ Y)
    {M N : Modules.Mod Y} {U V T D : Opens Y} {W : Opens X} {r s : ℕ}
    {I : Type u} [Fintype I]

def triv (e : Triv M U r) : Triv ((inverse f).obj M) (preimage f U) r :=
  Triv.reindex (chart f e.toChart) Equiv.ulift

theorem triv_coord (e : Triv M U r) (k : T ≤ U) (a : sec M T) (i : Fin r) :
    (triv f e).coord (le f k) (pullSection f M T a) i = ringMap f T (e.coord k a i) :=
  congrFun (coord f e.toChart k a) (ULift.up i)

theorem triv_basis (e : Triv M U r) (k : T ≤ U) (i : Fin r) :
    (triv f e).basis (le f k) i = pullSection f M T (e.basis k i) := by
  apply ((triv f e).coord (le f k)).injective
  funext j
  rw [triv_coord f e k,Triv.basis,Triv.basis,LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]
  by_cases h : j = i <;> simp [h]

def frames (b : Frames M r) : Frames ((inverse f).obj M) r where
  I := b.I
  U i := preimage f (b.U i)
  cover := top_unique fun x _ ↦ Opens.mem_iSup.mpr (b.around (atBase f x))
  e i := triv f (b.e i)

theorem rank (h : Rank M r) : Rank ((inverse f).obj M) r :=
  (frames f (Frames.ofRank h)).rank

theorem invertible (h : Modules.Invertible M) :
    Modules.Invertible ((inverse f).obj M) := rank f h

theorem finite (h : FiniteLocallyFree M) : FiniteLocallyFree ((inverse f).obj M) := by
  apply locally_trivial_iff.mpr
  intro x
  obtain ⟨U,hu,r,⟨e⟩⟩ := locally_trivial h (atBase f x)
  exact ⟨preimage f U,hu,r,⟨triv f e⟩⟩

variable [∀ y : Y, Nontrivial (Y.presheaf.stalk y)] [∀ x : X, Nontrivial (X.presheaf.stalk x)]

theorem rank_at (h : FiniteLocallyFree M) (x : X) :
    Twist.rank (finite f h) x = Twist.rank h (atBase f x) := by
  obtain ⟨U,hu,⟨e⟩⟩ := exists_frame h (atBase f x)
  exact (triv f e).rank_eq _ hu

theorem level_preimage (h : FiniteLocallyFree M) (r : ℕ) :
    level (finite f h) r = preimage f (level h r) := by
  ext x
  exact (mem_level _ _).trans (by rw [rank_at]; exact Iff.rfl)

end ANNS.ChapterII.Ringed.FramePullback
