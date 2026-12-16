module

public import ANNS.ChapterII.RestrictCoeffsSupports
public import ANNS.ChapterII.DerivedSquareSideNatural

/-! # ANNS II.3.66, II.3.69–73. Inclusions of supports and the natural map to ordinary cohomology. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.SheafModules.Restriction

universe u
variable {X : TopCat.{u}} {R S T : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
    (α : R ⟶ S) (Φ : Supports X)
attribute [local instance] ANNS.ChapterII.sections_additive lemma_3_69
attribute [local instance] left right

variable {Φ Ψ : Supports X}

theorem enlarge (h : Φ.sets ⊆ Ψ.sets) (M : SheafOfModules.{u} S) (q : ℕ) :
    (scalars α ⊤).map ((enlargeH S h q).app M) ≫ (comparison α Ψ q).hom.app M =
      (comparison α Φ q).hom.app M ≫ (enlargeH R h q).app ((change α).obj M) :=
  DerivedSquare.side_natural (change α) (scalars α ⊤) (sections α Φ) (acyclic α Φ)
    (sections α Ψ) (acyclic α Ψ) (enlargeSupport S h) (enlargeSupport R h)
    (fun _ ↦ rfl) M q

theorem discard (Φ : Supports X) (M : SheafOfModules.{u} S) (q : ℕ) :
    (scalars α ⊤).map ((discardH S Φ q).app M) ≫ (ordinary α ⊤ q).hom.app M =
      (comparison α Φ q).hom.app M ≫ (discardH R Φ q).app ((change α).obj M) :=
  DerivedSquare.side_natural (change α) (scalars α ⊤) (sections α Φ) (acyclic α Φ)
    (onOpen α ⊤) (onOpen_acyclic α ⊤) (discardSupport S Φ) (discardSupport R Φ)
    (fun _ ↦ rfl) M q

theorem forgetCompact [T2Space X] (M : SheafOfModules.{u} S) (q : ℕ) :
    (scalars α ⊤).map ((discardH S (Supports.compact X) q).app M) ≫
        (ordinary α ⊤ q).hom.app M =
      (comparison α (Supports.compact X) q).hom.app M ≫
        (discardH R (Supports.compact X) q).app ((change α).obj M) :=
  discard α _ M q

end ANNS.ChapterII.SheafModules.Restriction
