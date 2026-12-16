module

public import ANNS.ChapterII.RestrictCoeffsAcyclic
public import ANNS.ChapterII.DerivedSquareSideResolution

/-! # ANNS II.3.66, II.3.69–73. Evaluate both natural comparisons on any acyclic resolution, with the derived sign. -/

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

open ResolutionCycles ResolutionSign HomologicalComplex

variable {M : SheafOfModules.{u} S} {K : CochainComplex (SheafOfModules.{u} S) ℕ}
    {a : M ⟶ K.X 0}

theorem comparison_canonical (h : IsAcyclicResolution (gamma S Φ) K a) (q : ℕ) :
    (comparison α Φ q).hom.app M ≫ (canonical (gamma R Φ) (resolution α Φ h) q).hom =
    (scalars α ⊤).map (canonical (gamma S Φ) h q).hom ≫
      (DerivedSquare.classIso (scalars α ⊤) (applied (gamma S Φ) K) q).inv := by
  have t := DerivedSquare.side_canonical (change α) (scalars α ⊤)
    (sections α Φ) (acyclic α Φ) h (resolution α Φ h) q
  have he : ((NatIso.mapHomologicalComplex (sections α Φ) _).app K).hom =
      𝟙 (applied ((gamma S Φ) ⋙ scalars α ⊤) K) := rfl
  rw [he,homologyMap_id] at t
  erw [Category.comp_id] at t
  exact t

theorem ordinary_canonical (U : Opens X) (h : IsAcyclicResolution (SheafOfModules.evaluation S (op U)) K a) (q : ℕ) :
    (ordinary α U q).hom.app M ≫ (canonical (SheafOfModules.evaluation R (op U)) (ordinary_resolution α U h) q).hom =
    (scalars α U).map (canonical (SheafOfModules.evaluation S (op U)) h q).hom ≫
      (DerivedSquare.classIso (scalars α U) (applied (SheafOfModules.evaluation S (op U)) K) q).inv := by
  have t := DerivedSquare.side_canonical (change α) (scalars α U)
    (onOpen α U) (onOpen_acyclic α U) h (ordinary_resolution α U h) q
  have he : ((NatIso.mapHomologicalComplex (onOpen α U) _).app K).hom =
      𝟙 (applied ((SheafOfModules.evaluation S (op U)) ⋙ scalars α U) K) := rfl
  rw [he,homologyMap_id] at t
  erw [Category.comp_id] at t
  exact t

end ANNS.ChapterII.SheafModules.Restriction
