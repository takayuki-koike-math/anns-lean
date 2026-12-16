module

public import ANNS.ChapterII.RingedRankFiber
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-! # II.3.103. The local rank is the dimension of the fiber -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

namespace ANNS.ChapterII.Ringed


namespace Descent
open OrderedCech OrderedCech.Comparison
attribute [local instance] has_ext
universe u
variable {X : RingedSpace.{u}}

open Modules
variable {M : Modules.Mod X} {U V W T D : Opens X}
variable {N : Modules.Mod X} {ι : Type u} {P : ι → Opens X}

open Descent.Frame

namespace Twist
open MonoidalCategory
open scoped TensorProduct

variable {A B : pre X}

open SheafOfModules

open LocalCoordinates

variable [∀ x : X, IsLocalRing (X.presheaf.stalk x)]

attribute [local instance] fiberAction

/-- The literal ordering of factors in ANNS, with multiplication on the second factor. -/
def residueRank (M : Modules.Mod X) (x : X) : ℕ :=
  Module.finrank (κ x) (stalk M x ⊗[X.presheaf.stalk x] κ x)

theorem rank_eq_finrank_fiber (h : FiniteLocallyFree M) (x : X) :
    rank h x = Module.finrank (κ x) (stalk M x ⊗[X.presheaf.stalk x] κ x) := by
  have Hh := h
  obtain ⟨q,hq,hf⟩ := Hh
  have H : iSup q.X = ⊤ := (Opens.coversTop_iff _ _).mp q.coversTop
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (show x ∈ iSup q.X by rw [H]; trivial)
  have := (hf.isFiniteType i).finite
  exact (RankAt.unique (rank_exists h x).choose_spec (rank_on q i hi)).trans
    (fiberBasis_card (chart q i) hi).symm

theorem rank_eq_residueRank (h : FiniteLocallyFree M) : rank h = residueRank M :=
  funext (rank_eq_finrank_fiber h)

theorem rank_eq_finrank_baseChange (h : FiniteLocallyFree M) (x : X) :
    rank h x = Module.finrank (κ x) (κ x ⊗[X.presheaf.stalk x] stalk M x) :=
  (rank_eq_finrank_fiber h x).trans (swap M x).finrank_eq

theorem residueRank_locally_constant (h : FiniteLocallyFree M) :
    IsLocallyConstant (residueRank M) :=
  (rank_eq_residueRank h) ▸ rank_locally_constant h

theorem residueRank_fixed {r : ℕ} (h : Rank M r) (x : X) : residueRank M x = r :=
  (rank_eq_finrank_fiber h.finite x).symm.trans (rank_fixed h x)

theorem fiber_finite (h : FiniteLocallyFree M) (x : X) :
    FiniteDimensional (κ x) (stalk M x ⊗[X.presheaf.stalk x] κ x) := by
  obtain ⟨q,hq,hf⟩ := h
  have H : iSup q.X = ⊤ := (Opens.coversTop_iff _ _).mp q.coversTop
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (show x ∈ iSup q.X by rw [H]; trivial)
  have := (hf.isFiniteType i).finite
  exact Module.Finite.of_basis (fiberBasis (chart q i) hi)


end Twist
end Descent
end ANNS.ChapterII.Ringed
