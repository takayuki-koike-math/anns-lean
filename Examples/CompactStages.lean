import ANNS.ChapterII.LocalizationExhaustion

open CategoryTheory TopologicalSpace ANNS ANNS.ChapterII

noncomputable section

universe u

open CategoryTheory.Limits SheafModules SheafModules.Localization
open SheafModules.CompactSequence (outside)
variable {X : TopCat.{u}} [T2Space X] (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    (F : SheafOfModules.{u} R) (q : ℕ)

-- No countability or local compactness is needed for the first two tests.
example (z : (compactCohomology R q).obj F) :
    ∃ (C : Compacts X) (x : HK R F C q), toCompact R F C q x = z :=
  compact_rep R F q z

example (C D : Compacts X) (x : HK R F C q) (y : HK R F D q) :
    toCompact R F C q x = toCompact R F D q y ↔
      ∃ (L : Compacts X) (i : C ⟶ L) (j : D ⟶ L),
        changeK R F i q x = changeK R F j q y :=
  toCompact_eq R F C D q x y

-- Given an exhaustion, both colimits may use just its countably many stages.
example (K : CompactExhaustion X) :
    colimit (exhaust K ⋙ compactDiagram R F q) ≅ (compactCohomology R q).obj F :=
  compactExhaustionIso R F K q

example (K : CompactExhaustion X) (n : ℕ) :
    colimit.ι (exhaust K ⋙ diagram R F q) n ≫ (atInfinityExhaustion R F K q).hom ≫
        connecting R F q =
      boundary R (outside ((exhaust K).obj n)) F q ≫
        colimit.ι (exhaust K ⋙ compactDiagram R F (q+1)) n ≫ (compactExhaustionIso R F K (q+1)).hom :=
  exhaustion_boundary R F K q n
