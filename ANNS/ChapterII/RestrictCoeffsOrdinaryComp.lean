module

public import ANNS.ChapterII.RestrictCoeffsComposition

/-! # ANNS II.3.66, II.3.69–73. Compose changes of rings for cohomology on an arbitrary open. -/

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

theorem ordinary_comp (U : Opens X) (M : SheafOfModules.{u} T) (q : ℕ) :
    (scalars α U).map ((ordinary β U q).hom.app M) ≫
      (ordinary α U q).hom.app ((change β).obj M) =
    (ordinary (α ≫ β) U q).hom.app M := by
  let m := fun (Y : SheafOfModules.{u} T) q ↦ (scalars α U).map
    ((ordinary β U q).hom.app Y) ≫ (ordinary α U q).hom.app ((change β).obj Y)
  refine DerivedSquare.side_unique (change (α ≫ β)) (scalars (α ≫ β) U)
    (onOpen (α ≫ β) U) (onOpen_acyclic (α ≫ β) U) m ?_ ?_ M q
  · intro Y
    change (_ ≫ _) ≫ (sheafCohomology_zero X R U).hom.app ((change α).obj ((change β).obj Y)) = _
    rw [Category.assoc,ordinary_zero,← CategoryTheory.Functor.map_comp,ordinary_zero]
    exact (Category.comp_id _).symm
  · intro C h _ n
    change (scalars α U).map ((scalars β U).map (derivedBoundary (SheafOfModules.evaluation T (op U)) h n)) ≫
      (scalars α U).map ((ordinary β U (n+1)).hom.app C.X₁) ≫ _ = _
    rw [← Category.assoc,← CategoryTheory.Functor.map_comp,ordinary_boundary,
      CategoryTheory.Functor.map_comp,Category.assoc]
    exact (congrArg ((scalars α U).map ((ordinary β U n).hom.app C.X₃) ≫ ·)
      (ordinary_boundary α U (h.map_of_exact (change β)) n)).trans (Category.assoc _ _ _).symm

end ANNS.ChapterII.SheafModules.Restriction
