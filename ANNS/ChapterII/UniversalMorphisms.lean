module

public import Mathlib.CategoryTheory.Adjunction.Basic

/-! # ANNS II.3.12--13: universal morphisms and their unique compatible isomorphism -/

@[expose] public section
noncomputable section

open CategoryTheory

namespace ANNS.ChapterII

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]

/-- II.3.12, the universal morphism from the object `X` to the functor `G`.
The factorization is the literal composition displayed in ANNS. -/
def UniversalFrom (G : D ⥤ C) (X : C) (R : D) (η : X ⟶ G.obj R) : Prop :=
  ∀ (Y : D) (f : X ⟶ G.obj Y), ∃! g : R ⟶ Y, η ≫ G.map g = f

/-- The dual universal morphism, from `G` to `X`. -/
def UniversalTo (G : D ⥤ C) (X : C) (R : D) (ε : G.obj R ⟶ X) : Prop :=
  ∀ (Y : D) (f : G.obj Y ⟶ X), ∃! g : Y ⟶ R, G.map g ≫ ε = f

variable {G : D ⥤ C} {X : C} {R R' : D}

def universalFromEquiv {η : X ⟶ G.obj R} (h : UniversalFrom G X R η) (Y : D) :
    (R ⟶ Y) ≃ (X ⟶ G.obj Y) :=
  Equiv.ofBijective (fun g => η ≫ G.map g) ⟨by
    intro f g he
    obtain ⟨k, _, hk⟩ := h Y (η ≫ G.map g)
    exact (hk f he).trans (hk g rfl).symm, by
    intro f
    obtain ⟨g, hg, _⟩ := h Y f
    exact ⟨g, hg⟩⟩

theorem universalFromEquiv_apply {η : X ⟶ G.obj R}
    (h : UniversalFrom G X R η) (Y : D) (f : R ⟶ Y) :
    universalFromEquiv h Y f = η ≫ G.map f := rfl

def universalToEquiv {ε : G.obj R ⟶ X} (h : UniversalTo G X R ε) (Y : D) :
    (Y ⟶ R) ≃ (G.obj Y ⟶ X) :=
  Equiv.ofBijective (fun g => G.map g ≫ ε) ⟨by
    intro f g he
    obtain ⟨k, _, hk⟩ := h Y (G.map g ≫ ε)
    exact (hk f he).trans (hk g rfl).symm, by
    intro f
    obtain ⟨g, hg, _⟩ := h Y f
    exact ⟨g, hg⟩⟩

theorem universalToEquiv_apply {ε : G.obj R ⟶ X}
    (h : UniversalTo G X R ε) (Y : D) (f : Y ⟶ R) :
    universalToEquiv h Y f = G.map f ≫ ε := rfl

/-- II.3.13, including uniqueness among all compatible isomorphisms. -/
theorem proposition_3_13 {η : X ⟶ G.obj R} {η' : X ⟶ G.obj R'}
    (h : UniversalFrom G X R η) (h' : UniversalFrom G X R' η') :
    ∃! e : R ≅ R', η ≫ G.map e.hom = η' := by
  let f := (universalFromEquiv h R').symm η'
  let g := (universalFromEquiv h' R).symm η
  have hf : η ≫ G.map f = η' := (universalFromEquiv h R').apply_symm_apply η'
  have hg : η' ≫ G.map g = η := (universalFromEquiv h' R).apply_symm_apply η
  have hfg : f ≫ g = 𝟙 R := by
    apply (universalFromEquiv h R).injective
    change η ≫ G.map (f ≫ g) = η ≫ G.map (𝟙 R)
    rw [G.map_comp, ← Category.assoc, hf, hg, G.map_id, Category.comp_id]
  have hgf : g ≫ f = 𝟙 R' := by
    apply (universalFromEquiv h' R').injective
    change η' ≫ G.map (g ≫ f) = η' ≫ G.map (𝟙 R')
    rw [G.map_comp, ← Category.assoc, hg, hf, G.map_id, Category.comp_id]
  refine ⟨⟨f, g, hfg, hgf⟩, hf, ?_⟩
  intro e he
  apply Iso.ext
  exact (universalFromEquiv h R').injective (he.trans hf.symm)

/-- II.3.13, the dual assertion for universal morphisms to an object. -/
theorem proposition_3_13_dual {ε : G.obj R ⟶ X} {ε' : G.obj R' ⟶ X}
    (h : UniversalTo G X R ε) (h' : UniversalTo G X R' ε') :
    ∃! e : R ≅ R', G.map e.hom ≫ ε' = ε := by
  let f := (universalToEquiv h' R).symm ε
  let g := (universalToEquiv h R').symm ε'
  have hf : G.map f ≫ ε' = ε := (universalToEquiv h' R).apply_symm_apply ε
  have hg : G.map g ≫ ε = ε' := (universalToEquiv h R').apply_symm_apply ε'
  have hfg : f ≫ g = 𝟙 R := by
    apply (universalToEquiv h R).injective
    change G.map (f ≫ g) ≫ ε = G.map (𝟙 R) ≫ ε
    rw [G.map_comp, Category.assoc, hg, hf, G.map_id, Category.id_comp]
  have hgf : g ≫ f = 𝟙 R' := by
    apply (universalToEquiv h' R').injective
    change G.map (g ≫ f) ≫ ε' = G.map (𝟙 R') ≫ ε'
    rw [G.map_comp, Category.assoc, hf, hg, G.map_id, Category.id_comp]
  refine ⟨⟨f, g, hfg, hgf⟩, hf, ?_⟩
  intro e he
  apply Iso.ext
  exact (universalToEquiv h' R).injective (he.trans hf.symm)

end ANNS.ChapterII
