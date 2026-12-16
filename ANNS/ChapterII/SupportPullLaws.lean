module

public import ANNS.ChapterII.SupportPullForget

/-! # ANNS II.3.69–73, II.3.79. Identity and composition for pullbacks with supports, without separation assumptions. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.SheafModules.AbelianSupports

universe u

open OrderedCech OrderedCech.Comparison
open OrderedCech.Comparison.BaseMap
attribute [local instance] OrderedCech.has_ext ANNS.ChapterII.sections_additive lemma_3_69 enough BaseMap.additive BaseMap.left BaseMap.right
variable {X Y Z : TopCat.{u}} {Φ Φ' : Supports X} {Ψ Ψ' : Supports Y} {Ω : Supports Z}
    {F F' : AbSheaf X} {G G' : AbSheaf Y} {B : AbSheaf Z}
    (f : Y ⟶ X)


theorem supportedPull_id (F : AbSheaf X) (q : ℕ) :
    supportedPull (𝟙 X) (pulls_id Φ) (identity F) q = 𝟙 ((H Φ q).obj F) := by
  induction q generalizing F with
  | zero =>
    rw [← cancel_epi ((Γ Φ).toRightDerivedZero.app F),supportedPull_base,Category.comp_id]
    have e : onSections (𝟙 X) (pulls_id Φ) (identity F) = 𝟙 _ := by ext s; rfl
    rw [e,Category.id_comp]
  | succ q ih =>
    have h' {D D' : AbSheaf X} (k : D ⟶ D') :
        k ≫ identity D' = identity D ≫ (push (𝟙 X)).map k := by
      ext V s
      rfl
    have := DerivedSquare.boundary_epi (F := Γ Φ) (seq F) q
    rw [← cancel_epi (derivedBoundary (Γ Φ) (seq F) q),Category.comp_id,
      supportedPull_boundary (𝟙 X) (pulls_id Φ) (seq F) (seq F) (identity F)
        (identity _) (identity _) (h' _) (h' _),ih,Category.id_comp]

theorem supportedPull_comp (hf : Pulls f Φ Ψ) (a : F ⟶ (push f).obj G)
    (g : Z ⟶ Y) (hg : Pulls g Ψ Ω) (b : G ⟶ (push g).obj B) (q : ℕ) :
    supportedPull (g ≫ f) (pulls_comp f g hf hg) (compose f a g b) q =
      supportedPull f hf a q ≫ supportedPull g hg b q := by
  induction q generalizing F G B with
  | zero =>
    rw [← cancel_epi ((Γ Φ).toRightDerivedZero.app F),supportedPull_base,
      ← Category.assoc,supportedPull_base,Category.assoc,supportedPull_base,← Category.assoc]
    have e : onSections (g ≫ f) (pulls_comp f g hf hg) (compose f a g b) =
        onSections f hf a ≫ onSections g hg b := by ext s; rfl
    rw [e]
  | succ q ih =>
    obtain ⟨p,t,hp,ht⟩ := row_extension f (R := row G) (seq F) a
    obtain ⟨r,s,hr,hs⟩ := row_extension g (R := row B) (seq G) b
    have := DerivedSquare.boundary_epi (F := Γ Φ) (seq F) q
    rw [← cancel_epi (derivedBoundary (Γ Φ) (seq F) q),
      supportedPull_boundary (g ≫ f) (pulls_comp f g hf hg) (seq F) (seq B) _
        (compose f p g r) (compose f t g s)
        (compose_square f g a p b r hp hr) (compose_square f g p t r s ht hs),
      ← Category.assoc (derivedBoundary _ _ _),
      supportedPull_boundary f hf (seq F) (seq G) a p t hp ht,Category.assoc,
      supportedPull_boundary g hg (seq G) (seq B) b r s hr hs,ih,Category.assoc]

end ANNS.ChapterII.SheafModules.AbelianSupports
