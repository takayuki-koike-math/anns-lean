module

public import ANNS.ChapterII.IntrinsicSections
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import ANNS.ChapterII.DerivedSquareDerived

/-! # ANNS II.3.74. Intrinsic compactly supported cohomology of an open subspace. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.SheafModules.CompactMV.Intrinsic

universe u

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    (W : Opens X)

open MayerVietoris (res underlying)
open HomologicalComplex
variable [T2Space X]

attribute [local instance] lemma_3_69

instance compactSections_add : (compactSections R W).Additive :=
  gamma_additive (X := TopCat.of W) _ _

instance compactSections_left : PreservesFiniteLimits (compactSections R W) :=
  lemma_3_69 (X := TopCat.of W) _ _

/-- Flabby resolutions restrict to compact-section-acyclic resolutions.
No paracompactness is needed here. -/
theorem acyclic (I : SheafOfModules.{u} R) (_ : Injective I) :
    definition_3_48 (compactSections R W) ((onOpen R W).obj I) :=
  proposition_3_70_i (X := TopCat.of W) (onRing R W) _ (onOpen_flabby R W
    (injective_isFlabby R I))

abbrev localModules (q : ℕ) :=
  onOpen R W ⋙ compactCohomology (X := TopCat.of W) (onRing R W) q ⋙ restrictScalars R W

/-- The comparison retains the full module structure over the ring of
ambient sections, including for noncommutative rings. -/
def modules (q : ℕ) :
    cohomologyWithSupports R (withinOpen W) q ≅ localModules R W q :=
  DerivedSquare.derived (onOpen R W) (restrictScalars R W) (G := compactSections R W)
    (restrictIso R W) (acyclic R W) q

abbrev localGroups (q : ℕ) :=
  onOpen R W ⋙ LocalSequence.supportGroups (X := TopCat.of W)
    (onRing R W) (Supports.compact _) q

/-- The intrinsic interpretation of the supported groups in II.3.74. -/
def comparison (q : ℕ) : groups R W q ≅ localGroups R W q :=
  CategoryTheory.Functor.isoWhiskerRight (modules R W q) (underlying R ⊤)

theorem compare_natural {F G : SheafOfModules.{u} R} (f : F ⟶ G) (q : ℕ) :
    (groups R W q).map f ≫ (comparison R W q).hom.app G =
      (comparison R W q).hom.app F ≫ (localGroups R W q).map f :=
  (comparison R W q).hom.naturality f

theorem compare_resolution {F : SheafOfModules.{u} R}
    {K : CochainComplex (SheafOfModules.{u} R) ℕ} {a : F ⟶ K.X 0}
    (h : IsAcyclicResolution (gamma R (withinOpen W)) K a)
    (h' : IsAcyclicResolution (compactSections R W) (ResolutionCycles.applied (onOpen R W) K)
      ((onOpen R W).map a)) (q : ℕ) :
    (modules R W q).app F = DerivedSquare.comparison (onOpen R W) (restrictScalars R W)
      (restrictIso R W) h h' q :=
  DerivedSquare.derived_eq (onOpen R W) (restrictScalars R W) (restrictIso R W)
    h h' (acyclic R W) q

end ANNS.ChapterII.SheafModules.CompactMV.Intrinsic
