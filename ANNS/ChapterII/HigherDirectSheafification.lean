module

public import ANNS.ChapterII.HigherDirectSections

/-! # ANNS II.3.100. The presheaf of local cohomology and its associated module sheaf (Stacks 01E4) -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

namespace ANNS.ChapterII

universe u

namespace Ringed.Modules

open SheafModules LerayFive
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 190000

variable {X Y : RingedSpace.{u}} (f : X ⟶ Y)

abbrev raw (Y : RingedSpace.{u}) :=
  SheafOfModules.forget.{u} (ring Y) ⋙ PresheafOfModules.restrictScalars (𝟙 (ring Y).obj)

abbrev associated (Y : RingedSpace.{u}) :=
  PresheafOfModules.sheafification.{u} (𝟙 (ring Y).obj)

def sheafifyRaw (Y : RingedSpace.{u}) : raw Y ⋙ associated Y ≅ 𝟭 _ :=
  asIso (PresheafOfModules.sheafificationAdjunction (𝟙 (ring Y).obj)).counit

variable {F : Mod X} (I : InjectiveResolution F) (n : ℕ)

abbrev resolutionImage := ((direct f).mapHomologicalComplex _).obj I.cocomplex

abbrev localComplex := ((raw Y).mapHomologicalComplex _).obj (resolutionImage f I)

def localCohomology := (localComplex f I).homology n

def higher_sheafification : (definition_3_100 f n).obj F ≅
    (associated Y).obj (localCohomology f I n) := by
  let e := (NatIso.mapHomologicalComplex (sheafifyRaw Y) (ComplexShape.up ℕ)).app (resolutionImage f I)
  let w := e ≪≫ (Functor.mapHomologicalComplexIdIso _ _).app (resolutionImage f I)
  exact higher_resolution f I n ≪≫
    (HomologicalComplex.homologyFunctor _ (ComplexShape.up ℕ) n).mapIso w.symm ≪≫
      ((localComplex f I).sc n).mapHomologyIso (associated Y)

end Ringed.Modules

end ANNS.ChapterII
