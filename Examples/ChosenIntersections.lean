import ANNS.ChapterII.CechSectionChosen

open CategoryTheory TopologicalSpace ANNS ANNS.ChapterII

noncomputable section

open OrderedCech OrderedCech.Comparison OrderedCech.Comparison.FrechetCech
open OnOpens

variable {X : TopCat.{0}} {Z : Set X} {F : AbSheaf X}
    (P : ℕ → Along.Stage Z F) (v : Scalars F) (a : OnOpens F (Used P))

example (U : Opens X) (h : Used P U) :
    (a.extend v).unif U = a.unif U h :=
  a.on_chosen v h

example (h : a.FrechetOn v) (m q : ℕ) :
    letI := a.extend v
    Frechet (A F (P m).family q) :=
  stage_cochains v P a h m q
