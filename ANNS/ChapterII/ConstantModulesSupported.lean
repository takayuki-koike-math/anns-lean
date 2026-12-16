module

public import ANNS.ChapterII.ConstantModulesDerived
public import ANNS.ChapterII.ConstantModulesLeft

/-! # ANNS II.3.58, II.3.66. Compute the actual right-derived section functor with supports for module-valued sheaves. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.SheafModules.ConstantRing

universe u
variable {X : TopCat.{u}} {A : Type u} [Ring A]
    {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
    (α : constRing X A ⟶ R.obj)
    [Presheaf.IsLocallyInjective (Opens.grothendieckTopology X) α]
    [Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) α]

attribute [local instance] ANNS.ChapterII.sections_additive lemma_3_69

variable (Φ : Supports X)

def supportedSections :
    gamma R Φ ⋙ restrict α ⊤ ≅ functor α ⋙ Γ A Φ :=
  Iso.refl _

theorem supportedAcyclic (I : SheafOfModules.{u} R) (_ : Injective I) :
    definition_3_48 (Γ A Φ) ((functor α).obj I) := by
  have := injective α I
  exact definition_3_48_injective _ _

def supportedComparison (q : ℕ) :
    cohomologyWithSupports R Φ q ⋙ restrict α ⊤ ≅ functor α ⋙ withSupports A Φ q :=
  DerivedSquare.side (functor α) (restrict α ⊤)
    (supportedSections α Φ) (supportedAcyclic α Φ) q

theorem supported_iff (M : SheafOfModules.{u} R) :
    definition_3_48 (Γ A Φ) ((functor α).obj M) ↔ definition_3_48 (gamma R Φ) M :=
  DerivedSquare.side_acyclic_iff (functor α) (restrict α ⊤)
    (supportedSections α Φ) (supportedAcyclic α Φ) M

def discard (A : Type u) [Ring A] (Φ : Supports X) : Γ A Φ ⟶ sections A ⊤ where
  app F := ModuleCat.ofHom (withSupport Φ F).subtype
  naturality _ _ _ := rfl

abbrev discardH (A : Type u) [Ring A] (Φ : Supports X) (q : ℕ) :
    withSupports A Φ q ⟶ H A ⊤ q :=
  NatTrans.rightDerived (discard A Φ) q

theorem discard_natural (M : SheafOfModules.{u} R) (q : ℕ) :
    (restrict α ⊤).map ((SheafModules.discardH R Φ q).app M) ≫
      (comparison α ⊤ q).hom.app M =
    (supportedComparison α Φ q).hom.app M ≫ (discardH A Φ q).app ((functor α).obj M) :=
  DerivedSquare.side_natural (functor α) (restrict α ⊤)
    (supportedSections α Φ) (supportedAcyclic α Φ)
    (onOpen α ⊤) (acyclic α ⊤) (discardSupport R Φ) (discard A Φ)
    (fun _ ↦ rfl) M q

end ANNS.ChapterII.SheafModules.ConstantRing
