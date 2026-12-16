import ANNS.ChapterII.LocalCohomologyNatural

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ANNS.ChapterII ANNS.ChapterII.SheafModules ANNS.ChapterII.SheafModules.LocalSequence
open ANNS.ChapterII.MayerVietoris

universe u

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    (F G : SheafOfModules.{u} R) (f : F ⟶ G) (U : Opens X)

example (S : Supports X) (h : IsFlabby R F) : definition_3_48 (gamma R S) F :=
  proposition_3_70_i R S h

example (q : ℕ) :
    ExactPair (restrictH R F (le_top : U ≤ ⊤) q) (δ R U F q) :=
  ((proposition_3_71 R U F).2 q).2.1

example (q : ℕ) :
    δ R U F q ≫ (supportGroups R (off U) (q+1)).map f =
      (groups R U q).map f ≫ δ R U G q :=
  proposition_3_71_natural R U f q

example [T2Space X] [ParacompactSpace X] [LocallyCompactSpace X]
    (h : IsSoft R F) (n : ℕ) : IsZero ((compactCohomology R (n+1)).obj F) :=
  compact_soft_acyclic R h _ (Nat.succ_pos _)
