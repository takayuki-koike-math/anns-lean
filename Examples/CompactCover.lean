import ANNS.ChapterII.CompactMVFineComparison

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open ANNS.ChapterII ANNS.ChapterII.SheafModules ANNS.ChapterII.SheafModules.CompactMV

universe u

variable {X : TopCat.{u}} [T2Space X] [LocallyCompactSpace X]
    (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    (F G : SheafOfModules.{u} R) (f : F ⟶ G)
    {U V : Opens X} (h : U ⊔ V = ⊤) (n : ℕ)

example (s : Sec R F U) (hs : IsCompact (localSupport R F s)) :
    ∃! t : CS R F U, MayerVietoris.res R F le_top t.val = s :=
  extension_by_zero R F s hs

example : ExactPair (right R F U V n) (boundary R F h n) :=
  ((proposition_3_74 R F h).2 n).2.1

example : boundary R F h n ≫ (groups R (U ⊓ V) (n+1)).map f =
    (groups R ⊤ n).map f ≫ boundary R G h n :=
  proposition_3_74_natural R f h n
