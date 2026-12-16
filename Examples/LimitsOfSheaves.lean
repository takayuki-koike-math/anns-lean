import ANNS.ChapterII.ProjectiveCechTransfer
import ANNS.ChapterII.MilnorCanonical

open CategoryTheory CategoryTheory.Limits TopologicalSpace ANNS.ChapterII
open OrderedCech OrderedCech.Comparison OrderedCech.Comparison.Towers
noncomputable section
attribute [local instance] has_ext enough_towers
universe u

variable {X : TopCat.{u}} {ι : Type u} (D : ℕᵒᵖ ⥤ AbSheaf X)
    (U : ι → Opens X) (q : ℕ)

-- When cochains and the preceding Čech groups have surjective transitions,
-- the sheaf comparison is an isomorphism on a simultaneous Leray cover.
example (h : ∀ n k, Function.Surjective ((D ⋙ cochains U n).map (down k)))
    (hc : ∀ k, Function.Surjective ((D ⋙ classes U q).map (down k)))
    (hl : Leray (limit D) U) (hd : ∀ i, Leray (D.obj i) U) :
    IsIso (towerCanonical D (q+1)) :=
  remark_3_119_leray U D q (fun n ↦ ml_of_surj _ (h n)) (ml_of_surj _ hc) hl hd

-- Without the hypothesis on the preceding cohomology, surjectivity still holds.
example (h : ∀ n, ML (D ⋙ cochains U n)) : Epi (compare U D (q+1)) := by
  obtain ⟨i,w,hs⟩ := equation_90_canonical U D q h
  exact hs.epi_g
