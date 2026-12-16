module

public import ANNS.ChapterII.RestrictCoeffsAcyclic

/-! # ANNS II.3.66, II.3.69–73. Transitivity under a tower of coefficient sheaves. -/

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

variable (β : S ⟶ T)

theorem comp : change (α ≫ β) = change β ⋙ change α := rfl

theorem comp_scalars (U : Opens X) :
    scalars (α ≫ β) U = scalars β U ⋙ scalars α U := rfl

theorem comparison_comp (M : SheafOfModules.{u} T) (q : ℕ) :
    (scalars α ⊤).map ((comparison β Φ q).hom.app M) ≫
      (comparison α Φ q).hom.app ((change β).obj M) =
    (comparison (α ≫ β) Φ q).hom.app M := by
  let m := fun (Y : SheafOfModules.{u} T) q ↦ (scalars α ⊤).map
    ((comparison β Φ q).hom.app Y) ≫ (comparison α Φ q).hom.app ((change β).obj Y)
  refine DerivedSquare.side_unique (change (α ≫ β)) (scalars (α ≫ β) ⊤)
    (sections (α ≫ β) Φ) (acyclic (α ≫ β) Φ) m ?_ ?_ M q
  · intro Y
    change (_ ≫ _) ≫ (support_zero R Φ).hom.app ((change α).obj ((change β).obj Y)) = _
    rw [Category.assoc,zero,← CategoryTheory.Functor.map_comp,zero]
    exact (Category.comp_id _).symm
  · intro C h _ n
    change (scalars α ⊤).map ((scalars β ⊤).map (derivedBoundary (gamma T Φ) h n)) ≫
      (scalars α ⊤).map ((comparison β Φ (n+1)).hom.app C.X₁) ≫ _ = _
    rw [← Category.assoc,← CategoryTheory.Functor.map_comp,boundary,
      CategoryTheory.Functor.map_comp,Category.assoc]
    exact (congrArg ((scalars α ⊤).map ((comparison β Φ n).hom.app C.X₃) ≫ ·)
      (boundary α Φ (h.map_of_exact (change β)) n)).trans (Category.assoc _ _ _).symm

end ANNS.ChapterII.SheafModules.Restriction
