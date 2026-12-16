import ANNS.ChapterII.FreeExactRank

open CategoryTheory TopologicalSpace ANNS ANNS.ChapterII

noncomputable section

open AlgebraicGeometry Ringed Ringed.Modules Ringed.FreeGerms
open Ringed.Descent Ringed.Descent.Twist Ringed.Descent.Twist.LocalCoordinates
universe u
variable {X Y : RingedSpace.{u}} {M N : Modules.Mod X} {I : Type u}

-- The data consist of sections on ONE neighborhood giving a basis at every
-- point there. I can be infinite. The coproduct is in sheaves of modules.
example (D : Opens X) : (M.over D ≅ localFree D I) ≃ FrameGerms.Data M D I :=
  FreeGerms.equiv M D I

-- Local freeness in these criteria is an essential hypothesis.
example (h : Modules.LocallyFree M) :
    FiniteLocallyFree M ↔ M.IsFiniteType := by
  rw [finite_iff_finiteType,and_iff_right h]

example (h : Modules.LocallyFree M) (f : Y ⟶ X) :
    Modules.LocallyFree ((inverse f).obj M) :=
  pull_locallyFree f h

example (h : M.IsFiniteType) (x : X) :
    Module.Finite (X.presheaf.stalk x) (stalk M x) :=
  Family.finite_stalk h x

example (h : M.IsFiniteType) (k : N.IsFiniteType) :
    ((Modules.tensor N).obj M).IsFiniteType :=
  Family.tensor_finiteType h k

example {C : ShortComplex (Modules.Mod X)} (h : C.ShortExact) {r s : ℕ}
    (a : Rank C.X₁ r) (b : Rank C.X₃ s) : Rank C.X₂ (r+s) :=
  FreeGerms.Sequence.rank_add h a b
