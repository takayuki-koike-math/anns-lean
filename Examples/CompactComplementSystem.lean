import ANNS.ChapterII.CompactSequenceNaturality

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open ANNS.ChapterII ANNS.ChapterII.SheafModules ANNS.ChapterII.SheafModules.CompactSequence
open ANNS.ChapterII.MayerVietoris

universe u

variable {X : TopCat.{u}} [T2Space X] (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    (F G : SheafOfModules.{u} R) (f : F ⟶ G) (n : ℕ)

example : ExactPair (restrictionAtInfinity R F n) (δ R F n) :=
  ((proposition_3_72 R F).2 n).2.1

example (K : Compacts X) : restrictionAtInfinity R F n =
    restrictH R F (le_top : outside K ≤ ⊤) n ≫ colimit.ι (cohomologyDiagram R F n) K :=
  restriction_eq R K F n

example : δ R F n ≫ (LocalSequence.supportGroups R (Supports.compact X) (n+1)).map f =
    limitMap R f n ≫ δ R G n :=
  proposition_3_72_natural R f n
