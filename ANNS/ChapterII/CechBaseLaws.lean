module

public import ANNS.ChapterII.CechBaseRow

/-! # ANNS II.3.79–81. Functoriality on Ext for all spaces, independently of the comparison theorem. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 580000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.Comparison.BaseMap

universe u

open HomologicalComplex CategoryTheory.Abelian
attribute [local instance] has_ext enough
variable {X Y Z : TopCat.{u}} {ι κ τ : Type u}
    {U : ι → Opens X} {V : κ → Opens X} {n m : ℕ}
    {F F' : AbSheaf X} {G G' : AbSheaf Y} {B : AbSheaf Z}


theorem pullSheaf_id (x : Hs F n) : pullSheaf (𝟙 X) (identity F) n x = x := by
  induction n generalizing F with
  | zero =>
    obtain ⟨s,rfl⟩ := (atTop F).symm.surjective x
    rw [pullSheaf_section]
    rfl
  | succ n ih =>
    obtain ⟨y,rfl⟩ := connectingS_surj (seq F) n x
    have h' {D D' : AbSheaf X} (k : D ⟶ D') :
        k ≫ identity D' = identity D ≫ (push (𝟙 X)).map k := by
      ext V s
      rfl
    rw [pullSheaf_delta (𝟙 X) (seq F) (seq F) (identity F)
      (identity _) (identity _) (h' _) (h' _),ih]

theorem pullSheaf_comp (f : Y ⟶ X) (a : F ⟶ (push f).obj G)
    (g : Z ⟶ Y) (b : G ⟶ (push g).obj B) (x : Hs F n) :
    pullSheaf (g ≫ f) (compose f a g b) n x =
      pullSheaf g b n (pullSheaf f a n x) := by
  induction n generalizing F G B with
  | zero =>
    obtain ⟨s,rfl⟩ := (atTop F).symm.surjective x
    rw [pullSheaf_section,pullSheaf_section,pullSheaf_section]
    rfl
  | succ n ih =>
    obtain ⟨x,rfl⟩ := connectingS_surj (seq F) n x
    obtain ⟨p,q,hp,hq⟩ := row_extension f (R := row G) (seq F) a
    obtain ⟨r,s,hr,hs⟩ := row_extension g (R := row B) (seq G) b
    rw [pullSheaf_delta f (seq F) (seq G) a p q hp hq,
      pullSheaf_delta g (seq G) (seq B) b r s hr hs,
      pullSheaf_delta (g ≫ f) (seq F) (seq B) _ (compose f p g r) (compose f q g s)
        (compose_square f g a p b r hp hr) (compose_square f g p q r s hq hs),ih]

theorem pullSheaf_uniq (f : Y ⟶ X)
    (P : ∀ {A : AbSheaf X} {D : AbSheaf Y} (_a : A ⟶ (push f).obj D) (n : ℕ), Hs A n →+ Hs D n)
    (base : ∀ {A : AbSheaf X} {D : AbSheaf Y} (a : A ⟶ (push f).obj D) (s : S A.obj ⊤),
      P a 0 ((atTop A).symm s) = (atTop D).symm (sec f a ⊤ s))
    (step : ∀ {A : AbSheaf X} {D : AbSheaf Y} (a : A ⟶ (push f).obj D)
      (b : (row A).X₂ ⟶ (push f).obj (row D).X₂)
      (c : (row A).X₃ ⟶ (push f).obj (row D).X₃),
      (row A).f ≫ b = a ≫ (push f).map (row D).f →
      (row A).g ≫ c = b ≫ (push f).map (row D).g →
      ∀ n (x : Hs (row A).X₃ n),
        P a (n+1) (connectingS (seq A) n x) = connectingS (seq D) n (P c n x))
    (a : F ⟶ (push f).obj G) (x : Hs F n) : P a n x = pullSheaf f a n x := by
  induction n generalizing F G with
  | zero =>
    obtain ⟨s,rfl⟩ := (atTop F).symm.surjective x
    rw [base,pullSheaf_section]
  | succ n ih =>
    obtain ⟨y,rfl⟩ := connectingS_surj (seq F) n x
    obtain ⟨p,q,hp,hq⟩ := row_extension f (R := row G) (seq F) a
    rw [step a p q hp hq,pullSheaf_delta f (seq F) (seq G) a p q hp hq,ih]

end ANNS.ChapterII.OrderedCech.Comparison.BaseMap
