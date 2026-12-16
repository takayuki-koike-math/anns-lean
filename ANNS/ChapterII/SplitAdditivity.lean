module

public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-! # ANNS II.3.39. Detecting additivity without assuming that zero maps are preserved -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace ANNS.ChapterII

universe u v w z

variable {C : Type u} [Category.{v} C] [Abelian C]
    {D : Type w} [Category.{z} D] [Abelian D] (F : C ⥤ D)

/-- This condition makes sense before any proof that F maps zero to zero. -/
def ExactImage (S : ShortComplex C) : Prop :=
  ∃ h : F.map S.f ≫ F.map S.g = 0, (ShortComplex.mk (F.map S.f) (F.map S.g) h).Exact

abbrev standardSplit (X Y : C) : ShortComplex C :=
  ShortComplex.mk (biprod.inl : X ⟶ X ⊞ Y) biprod.snd (by simp)

theorem standardSplit_shortExact (X Y : C) : (standardSplit X Y).ShortExact :=
  (ShortComplex.Splitting.ofHasBinaryBiproduct X Y).shortExact

theorem remark_3_39_zero (h : ∀ X Y, ExactImage F (standardSplit X Y)) :
    F.PreservesZeroMorphisms where
  map_zero X Y := by
    obtain ⟨hz,_⟩ := h X Y
    rw [← F.map_comp] at hz
    simpa [standardSplit] using! hz

/-- The diagonal is carried to the sum of the two mapped inclusions. -/
theorem remark_3_39_diagonal (h : ∀ X Y, ExactImage F (standardSplit X Y)) (X : C) :
    F.map (biprod.lift (𝟙 X) (𝟙 X)) =
      F.map (biprod.inl : X ⟶ X ⊞ X) + F.map (biprod.inr : X ⟶ X ⊞ X) := by
  have := remark_3_39_zero F h
  obtain ⟨hz,hex⟩ := h X X
  let a := F.map (biprod.lift (𝟙 X) (𝟙 X)) - F.map (biprod.inr : X ⟶ X ⊞ X)
  have ha : a ≫ F.map (biprod.snd : X ⊞ X ⟶ X) = 0 := by
    simp only [a, Preadditive.sub_comp, ← F.map_comp, biprod.lift_snd, biprod.inr_snd, sub_self]
  let S := ShortComplex.mk (F.map (standardSplit X X).f) (F.map (standardSplit X X).g) hz
  have hi : Mono S.f := by
    change Mono (F.map (biprod.inl : X ⟶ X ⊞ X))
    infer_instance
  have hexists : ∃ l : F.obj X ⟶ F.obj X, l ≫ F.map (biprod.inl : X ⟶ X ⊞ X) = a :=
    ShortComplex.Exact.lift' (S := S) hex a ha
  obtain ⟨l,hl⟩ := hexists
  have hl' : l = 𝟙 _ := by
    have e := congrArg (· ≫ F.map (biprod.fst : X ⊞ X ⟶ X)) hl
    simpa only [a, Category.assoc, Preadditive.sub_comp, ← F.map_comp, biprod.inl_fst,
      biprod.lift_fst, biprod.inr_fst, F.map_id, F.map_zero, sub_zero, Category.comp_id] using e
  rw [hl', Category.id_comp] at hl
  exact sub_eq_iff_eq_add.mp hl.symm

/-- Even exactness in the middle just on the standard split sequences suffices. -/
theorem remark_3_39_split (h : ∀ X Y, ExactImage F (standardSplit X Y)) :
    F.Additive where
  map_add {X Y f g} := by
    rw [biprod.add_eq_lift_id_desc, F.map_comp, remark_3_39_diagonal F h,
      Preadditive.add_comp, ← F.map_comp, ← F.map_comp, biprod.inl_desc, biprod.inr_desc]

end ANNS.ChapterII
