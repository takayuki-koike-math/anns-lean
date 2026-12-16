module

public import ANNS.ChapterII.OpenDerivedSections
public import ANNS.ChapterII.DerivedSquareUnique

/-! # ANNS II.3.61, II.3.67. Compute ordinary cohomology on the subspace over the local ring of sections. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.SheafModules.OpenDerived

universe u

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    (W : Opens X)

open CompactMV.Intrinsic (onOpen onRing ambient_top ambient onOpen_flabby)
open MayerVietoris (underlying res)
open HomologicalComplex ResolutionCycles ResolutionSign
attribute [local instance] ANNS.ChapterII.sections_additive
variable (F : SheafOfModules.{u} R) {U V T : Opens X}

instance localEval_additive : (localEval R W).Additive := by
  unfold localEval SheafOfModules.evaluation
  infer_instance

theorem open_acyclic (I : SheafOfModules.{u} R) (_ : Injective I) :
    definition_3_48 (localEval R W) ((onOpen R W).obj I) :=
  flabby_acyclic (X := TopCat.of W) (onRing R W) ⊤ (onOpen_flabby R W
    (injective_isFlabby R I))

abbrev localModules (q : ℕ) :=
  onOpen R W ⋙ sheafCohomology (TopCat.of W) (onRing R W) ⊤ q ⋙ scalars R W

/-- H^q of evaluation at W is H^q of the restriction to W. No separation
or paracompactness assumptions. Both sides are modules over Γ(W,R). -/
def modules (q : ℕ) :
    sheafCohomology X R W q ≅ localModules R W q :=
  DerivedSquare.derived (onOpen R W) (scalars R W) (G := localEval R W)
    (sectionsIso R W) (open_acyclic R W) q

abbrev localGroups (q : ℕ) :=
  onOpen R W ⋙ MayerVietoris.groups (X := TopCat.of W) (onRing R W) ⊤ q

def comparison (q : ℕ) : MayerVietoris.groups R W q ≅ localGroups R W q :=
  CategoryTheory.Functor.isoWhiskerRight (modules R W q) (underlying R W)

def localZero : localModules R W 0 ≅ localSections R W :=
  CategoryTheory.Functor.isoWhiskerLeft (onOpen R W)
    (CategoryTheory.Functor.isoWhiskerRight
      (sheafCohomology_zero (TopCat.of W) (onRing R W) ⊤) (scalars R W))

theorem modules_zero :
    (modules R W 0).hom.app F ≫ (localZero R W).hom.app F =
      (sheafCohomology_zero X R W).hom.app F ≫ (toLocal R W).app F :=
  DerivedSquare.zero (onOpen R W) (scalars R W) (G := localEval R W)
    (sectionsIso R W) (open_acyclic R W) F

theorem modules_boundary {C : ShortComplex (SheafOfModules.{u} R)} (hC : C.ShortExact) (q : ℕ) :
    derivedBoundary (SheafOfModules.evaluation R (op W)) hC q ≫
        (modules R W (q+1)).hom.app C.X₁ =
    (modules R W q).hom.app C.X₃ ≫ (scalars R W).map
      (derivedBoundary (localEval R W) (hC.map_of_exact (onOpen R W)) q) :=
  DerivedSquare.derived_boundary (onOpen R W) (scalars R W) (G := localEval R W)
    (sectionsIso R W) (open_acyclic R W) hC q

theorem modules_resolution {K : CochainComplex (SheafOfModules.{u} R) ℕ} {a : F ⟶ K.X 0}
    (h : IsAcyclicResolution (SheafOfModules.evaluation R (op W)) K a)
    (h' : IsAcyclicResolution (localEval R W) (applied (onOpen R W) K)
      ((onOpen R W).map a)) (q : ℕ) :
    (modules R W q).app F = DerivedSquare.comparison (onOpen R W) (scalars R W)
      (sectionsIso R W) h h' q :=
  DerivedSquare.derived_eq (onOpen R W) (scalars R W) (sectionsIso R W)
    h h' (open_acyclic R W) q

end ANNS.ChapterII.SheafModules.OpenDerived
