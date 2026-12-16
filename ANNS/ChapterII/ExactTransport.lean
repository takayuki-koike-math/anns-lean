module

public import ANNS.ChapterII.DerivedFunctorBasics

/-! # ANNS II.3.47–49. Transporting exact pairs across isomorphisms -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace ANNS.ChapterII

universe u v

variable {D : Type u} [Category.{v} D] [Abelian D]
    {A B C A' B' C' : D}

/-- The zero composite is part of the assertion. -/
def ExactPair (f : A ⟶ B) (g : B ⟶ C) : Prop :=
  ∃ w : f ≫ g = 0, (ShortComplex.mk f g w).Exact

theorem ExactPair.transport {f : A ⟶ B} {g : B ⟶ C} {f' : A' ⟶ B'} {g' : B' ⟶ C'}
    (h : ExactPair f' g') (a : A ≅ A') (b : B ≅ B') (c : C ≅ C')
    (h₁ : f ≫ b.hom = a.hom ≫ f') (h₂ : g ≫ c.hom = b.hom ≫ g') :
    ExactPair f g := by
  obtain ⟨w,hw⟩ := h
  have hz : f ≫ g = 0 := by
    rw [← cancel_mono c.hom,Category.assoc,h₂,← Category.assoc,h₁,Category.assoc,w,comp_zero,zero_comp]
  exact ⟨hz,(ShortComplex.exact_iff_of_iso
    (ShortComplex.isoMk a b c h₁.symm h₂.symm)).mpr hw⟩

theorem ExactPair.mono {f : A ⟶ B} {g : B ⟶ C} (h : ExactPair f g)
    (hA : IsZero A) : Mono g := by
  obtain ⟨_,e⟩ := h
  exact e.mono_g (hA.eq_of_src _ _)

theorem ExactPair.epi {f : A ⟶ B} {g : B ⟶ C} (h : ExactPair f g)
    (hC : IsZero C) : Epi f := by
  obtain ⟨_,e⟩ := h
  exact e.epi_f (hC.eq_of_tgt _ _)

end ANNS.ChapterII
