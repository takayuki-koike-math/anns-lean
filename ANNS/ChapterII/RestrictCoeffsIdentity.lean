module

public import ANNS.ChapterII.RestrictCoeffsAcyclic

/-! # ANNS II.3.66, II.3.69–73. Identity maps of coefficient rings induce the identity on all cohomology groups. -/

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

theorem comparison_id (M : SheafOfModules.{u} S) (q : ℕ) :
    (comparison (𝟙 S) Φ q).hom.app M = 𝟙 ((gamma S Φ).rightDerived q |>.obj M) := by
  let m := fun (Y : SheafOfModules.{u} S) (n : ℕ) ↦ 𝟙 (((gamma S Φ).rightDerived n).obj Y)
  symm
  refine DerivedSquare.side_unique (change (𝟙 S)) (scalars (𝟙 S) ⊤) (sections (𝟙 S) Φ) (acyclic (𝟙 S) Φ) m ?_ ?_ M q
  · intro Y
    apply ConcreteCategory.hom_ext
    intro x
    rfl
  · intro C h _ n
    apply ConcreteCategory.hom_ext
    intro x
    rfl

theorem ordinary_id (U : Opens X) (M : SheafOfModules.{u} S) (q : ℕ) :
    (ordinary (𝟙 S) U q).hom.app M = 𝟙 ((SheafOfModules.evaluation S (op U)).rightDerived q |>.obj M) := by
  let m := fun (Y : SheafOfModules.{u} S) (n : ℕ) ↦ 𝟙 (((SheafOfModules.evaluation S (op U)).rightDerived n).obj Y)
  symm
  refine DerivedSquare.side_unique (change (𝟙 S)) (scalars (𝟙 S) U) (onOpen (𝟙 S) U) (onOpen_acyclic (𝟙 S) U) m ?_ ?_ M q
  · intro Y
    apply ConcreteCategory.hom_ext
    intro x
    rfl
  · intro C h _ n
    apply ConcreteCategory.hom_ext
    intro x
    rfl

end ANNS.ChapterII.SheafModules.Restriction
