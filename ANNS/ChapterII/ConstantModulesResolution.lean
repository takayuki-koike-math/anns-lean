module

public import ANNS.ChapterII.ConstantModulesSupported
public import ANNS.ChapterII.DerivedSquareSideResolution

/-! # ANNS II.3.58, II.3.66. Transport both acyclic resolutions and their canonical signed comparison. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.SheafModules.ConstantRing

universe u
variable {X : TopCat.{u}} {A : Type u} [Ring A]
    {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
    (α : constRing X A ⟶ R.obj)
    [Presheaf.IsLocallyInjective (Opens.grothendieckTopology X) α]
    [Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) α]
open ResolutionCycles ResolutionSign HomologicalComplex
attribute [local instance] ANNS.ChapterII.sections_additive lemma_3_69

variable {M : SheafOfModules.{u} R} {K : CochainComplex (SheafOfModules.{u} R) ℕ}
    {a : M ⟶ K.X 0}

theorem resolution (U : Opens X) (h : IsAcyclicResolution (SheafOfModules.evaluation R (op U)) K a) :
    IsAcyclicResolution (sections A U) (applied (functor α) K) ((functor α).map a) :=
  DerivedSquare.map_resolution (functor α) h (fun i ↦ (acyclic_iff α U _).mpr (h.acyclic i))

theorem resolution_canonical (U : Opens X) (h : IsAcyclicResolution (SheafOfModules.evaluation R (op U)) K a) (q : ℕ) :
    (comparison α U q).hom.app M ≫ (canonical (sections A U) (resolution α U h) q).hom =
    (restrict α U).map (canonical (SheafOfModules.evaluation R (op U)) h q).hom ≫
      (DerivedSquare.classIso (restrict α U) (applied (SheafOfModules.evaluation R (op U)) K) q).inv := by
  have t := DerivedSquare.side_canonical (functor α) (restrict α U)
    (onOpen α U) (acyclic α U) h (resolution α U h) q
  refine t.trans ?_
  exact congrArg (fun z ↦ _ ≫ z) ((congrArg (fun y ↦ _ ≫ y)
    (homologyMap_id _ _)).trans (Category.comp_id _))

theorem resolutionSupported (Φ : Supports X) (h : IsAcyclicResolution (gamma R Φ) K a) :
    IsAcyclicResolution (Γ A Φ) (applied (functor α) K) ((functor α).map a) :=
  DerivedSquare.map_resolution (functor α) h (fun i ↦ (supported_iff α Φ _).mpr (h.acyclic i))

theorem resolutionSupported_canonical (Φ : Supports X) (h : IsAcyclicResolution (gamma R Φ) K a) (q : ℕ) :
    (supportedComparison α Φ q).hom.app M ≫ (canonical (Γ A Φ) (resolutionSupported α Φ h) q).hom =
    (restrict α ⊤).map (canonical (gamma R Φ) h q).hom ≫
      (DerivedSquare.classIso (restrict α ⊤) (applied (gamma R Φ) K) q).inv := by
  have t := DerivedSquare.side_canonical (functor α) (restrict α ⊤)
    (supportedSections α Φ) (supportedAcyclic α Φ) h (resolutionSupported α Φ h) q
  refine t.trans ?_
  exact congrArg (fun z ↦ _ ≫ z) ((congrArg (fun y ↦ _ ≫ y)
    (homologyMap_id _ _)).trans (Category.comp_id _))

end ANNS.ChapterII.SheafModules.ConstantRing
