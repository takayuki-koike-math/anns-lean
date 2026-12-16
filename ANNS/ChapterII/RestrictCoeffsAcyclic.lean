module

public import ANNS.ChapterII.RestrictCoeffsSupports
public import ANNS.ChapterII.DerivedSquareSideUnique

/-! # ANNS II.3.66, II.3.69–73. Preserve and reflect acyclicity and transport arbitrary acyclic resolutions. -/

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

open ResolutionCycles

theorem acyclic_iff (M : SheafOfModules.{u} S) :
    definition_3_48 (gamma R Φ) ((change α).obj M) ↔ definition_3_48 (gamma S Φ) M :=
  DerivedSquare.side_acyclic_iff (change α) (scalars α ⊤) (sections α Φ) (acyclic α Φ) M

theorem ordinary_acyclic_iff (U : Opens X) (M : SheafOfModules.{u} S) :
    definition_3_48 (SheafOfModules.evaluation R (op U)) ((change α).obj M) ↔
    definition_3_48 (SheafOfModules.evaluation S (op U)) M :=
  DerivedSquare.side_acyclic_iff (change α) (scalars α U) (onOpen α U) (onOpen_acyclic α U) M

variable {M : SheafOfModules.{u} S} {K : CochainComplex (SheafOfModules.{u} S) ℕ}
    {a : M ⟶ K.X 0}

theorem resolution (h : IsAcyclicResolution (gamma S Φ) K a) :
    IsAcyclicResolution (gamma R Φ) (applied (change α) K) ((change α).map a) :=
  DerivedSquare.map_resolution (change α) h
    (fun i ↦ (acyclic_iff α Φ _).mpr (h.acyclic i))

theorem ordinary_resolution (U : Opens X)
    (h : IsAcyclicResolution (SheafOfModules.evaluation S (op U)) K a) :
    IsAcyclicResolution (SheafOfModules.evaluation R (op U)) (applied (change α) K)
      ((change α).map a) :=
  DerivedSquare.map_resolution (change α) h
    (fun i ↦ (ordinary_acyclic_iff α U _).mpr (h.acyclic i))

end ANNS.ChapterII.SheafModules.Restriction
